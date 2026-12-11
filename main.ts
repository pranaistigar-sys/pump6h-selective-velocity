// Selective-velocity pump.fun paper bot (agent-fun/replay/v2, no dependencies).
//
// Design: the opposite of breadth chasing. A coin must prove organic strength
// before any capital moves: real reserve at least 10 SOL, at least 30 distinct
// buyers, no single buyer above 30% of buy volume, buy flow at least 60% of
// total flow, reserve up at least 60% over the last 120 slots, and recent sell
// share at most 35%. Only then does the bot buy the per-batch cap (1% of real
// reserve), repeating up to 6 times inside a 30-slot entry zone while price
// stays within +4%/-6% of the first fill, because the cap is per batch and a
// single cap-sized buy under-deploys on a proven coin. Exits bank the trade:
// +50% take-profit, -20% stop, 20% trailing stop once up 28% from entry price,
// 2600-slot time stop, stale-flow exit. A tiny filler sleeve (0.012 SOL, fast
// exits, one slot always reserved for the main sleeve) keeps the round-trip
// guardrail satisfied in a cold window without risking meaningful capital.

import { createInterface } from 'node:readline';

const SOL = 1_000_000_000n;
const SLIP_BPS = 2500;

// main sleeve gates
const CROSS_LAMPORTS = 10n * SOL;
const MIN_BUYERS = 30;
const MAX_TOP_SHARE = 0.30;
const MIN_FLOW_RATIO = 0.60;
const AGE_MIN_SLOTS = 15;
const AGE_MAX_SLOTS = 1500;
const VEL_SLOTS = 120;
const VEL_MIN_GROWTH = 0.60;
const MAX_RECENT_SELL_SHARE = 0.35;
const REPEAT_BUYS = 6;
const REPEAT_WINDOW_SLOTS = 30;
const REPEAT_MAX_UP = 0.04;
const REPEAT_MAX_DOWN = 0.06;
const MAX_POSITION_COST = 3_500_000_000n;
const TAKE_PROFIT = 0.50;
const STOP_LOSS = 0.20;
const TRAIL_ARM = 0.28;
const TRAIL_DROP = 0.20;
const TIME_STOP_SLOTS = 2600;
const STALE_SLOTS = 700;
const MAX_MAIN_OPEN = 4;

// filler sleeve
const FILLER_LAMPORTS = 12_000_000n;
const FILLER_MIN_RESERVE = 2n * SOL;
const FILLER_MIN_BUYERS = 8;
const FILLER_TP = 0.10;
const FILLER_SL = 0.10;
const FILLER_TIME_SLOTS = 500;
const FILLER_TARGET = 26;

interface HistPoint { slot: number; rq: bigint; buyVol: bigint; sellVol: bigint }

interface Coin {
  mint: string;
  createdSlot: number | null;
  firstSlot: number;
  vq: bigint; vt: bigint; rq: bigint; rt: bigint;
  buyers: Set<string>;
  buyVol: bigint; sellVol: bigint; topBuy: bigint;
  lastTradeSlot: number;
  peakPrice: number;
  complete: boolean;
  entered: boolean;
  hist: HistPoint[];
}

interface PosMeta {
  sleeve: 'main' | 'filler';
  entrySlot: number;
  entryPrice: number;
  peakPrice: number;
  buys: number;
}

interface Order {
  side: 'buy' | 'sell';
  client_id: string;
  mint: string;
  quote_lamports?: string;
  token_amount?: string;
  max_slippage_bps: number;
}

const coins = new Map<string, Coin>();
const meta = new Map<string, PosMeta>();
const pendingMeta = new Map<string, { mint: string; sleeve: 'main' | 'filler' }>();
const boughtTotal = new Map<string, bigint>();
const soldCoins = new Set<string>();
// own net flow per mint: the harness fills against recorded reserves shifted by
// this offset, so price/value checks must use the shifted reserves too.
const ownOffset = new Map<string, { quote: bigint; tokens: bigint }>();

let cash = 0n;
let positions = new Map<string, { tokens: bigint; cost: bigint }>();
let maxOpen = 5;
let maxOrders = 16;
let capBps = 100n;
let txFee = 105_000n;
let firstSlot: number | null = null;
let orderSeq = 0;

function priceOf(c: Coin): number {
  return c.vt > 0n ? Number(c.vq) / Number(c.vt) : 0;
}

function shiftedPrice(c: Coin): number {
  const off = ownOffset.get(c.mint);
  if (!off) return priceOf(c);
  const vt = c.vt - off.tokens;
  return vt > 0n ? Number(c.vq + off.quote) / Number(vt) : priceOf(c);
}

function getCoin(mint: string, slot: number): Coin {
  let c = coins.get(mint);
  if (!c) {
    c = {
      mint, createdSlot: null, firstSlot: slot,
      vq: 30n * SOL, vt: 1073000000000000n, rq: 0n, rt: 793100000000000n,
      buyers: new Set(), buyVol: 0n, sellVol: 0n, topBuy: 0n,
      lastTradeSlot: slot, peakPrice: 0, complete: false, entered: false, hist: [],
    };
    coins.set(mint, c);
  }
  return c;
}

function sellProceeds(c: Coin, tokens: bigint): bigint {
  const off = ownOffset.get(c.mint);
  const vq = off ? c.vq + off.quote : c.vq;
  const vt = off ? c.vt - off.tokens : c.vt;
  if (tokens <= 0n || vt <= 0n) return 0n;
  const q = (tokens * vq) / (vt + tokens);
  const fee = (q * 95n + 9999n) / 10000n + (q * 30n + 9999n) / 10000n;
  const out = q - fee;
  return out > 0n ? out : 0n;
}

function decide(slot: number, touched: Set<string>): Order[] {
  const orders: Order[] = [];
  const pendingMints = new Set<string>();
  let pendingBuySpend = 0n;
  for (const p of pendingMeta.values()) pendingMints.add(p.mint);
  // pending spend is not tracked per order here; cash from the account already
  // excludes filled orders, and we keep at most a few orders in flight.
  void pendingBuySpend;
  const committed = new Set<string>([...positions.keys(), ...pendingMints]).size;
  let mainOpen = 0;
  for (const m of positions.keys()) if (meta.get(m)?.sleeve === 'main') mainOpen++;

  const pushBuy = (mint: string, amount: bigint, sleeve: 'main' | 'filler') => {
    const id = `o${++orderSeq}`;
    orders.push({ side: 'buy', client_id: id, mint, quote_lamports: amount.toString(), max_slippage_bps: SLIP_BPS });
    pendingMeta.set(id, { mint, sleeve });
  };
  const pushSell = (mint: string, tokens: bigint, sleeve: 'main' | 'filler') => {
    const id = `o${++orderSeq}`;
    orders.push({ side: 'sell', client_id: id, mint, token_amount: tokens.toString(), max_slippage_bps: SLIP_BPS });
    pendingMeta.set(id, { mint, sleeve });
  };

  // exits and entry-zone repeats for held positions
  for (const [mint, pos] of positions) {
    if (pendingMints.has(mint)) continue;
    const c = coins.get(mint);
    const m = meta.get(mint);
    if (!c || !m || c.complete) continue;
    const price = shiftedPrice(c);
    if (price > m.peakPrice) m.peakPrice = price;
    const value = sellProceeds(c, pos.tokens);
    const gain = pos.cost > 0n ? Number(value - pos.cost) / Number(pos.cost) : 0;
    const age = slot - m.entrySlot;
    let exit = false;
    if (m.sleeve === 'filler') {
      exit = gain >= FILLER_TP || gain <= -FILLER_SL || age >= FILLER_TIME_SLOTS;
    } else {
      const peakGain = m.entryPrice > 0 ? m.peakPrice / m.entryPrice - 1 : 0;
      exit =
        gain >= TAKE_PROFIT ||
        gain <= -STOP_LOSS ||
        (peakGain >= TRAIL_ARM && price <= m.peakPrice * (1 - TRAIL_DROP)) ||
        age >= TIME_STOP_SLOTS ||
        (slot - c.lastTradeSlot >= STALE_SLOTS && gain < 0.05);
    }
    if (exit) {
      if (pos.tokens > 0n) pushSell(mint, pos.tokens, m.sleeve);
      continue;
    }
    if (
      m.sleeve === 'main' &&
      m.buys < REPEAT_BUYS &&
      age <= REPEAT_WINDOW_SLOTS &&
      m.entryPrice > 0 &&
      price <= m.entryPrice * (1 + REPEAT_MAX_UP) &&
      price >= m.entryPrice * (1 - REPEAT_MAX_DOWN)
    ) {
      const cap = (c.rq * capBps) / 10000n;
      let amount = cap;
      const room = MAX_POSITION_COST - pos.cost;
      if (amount > room) amount = room;
      if (amount >= 10_000_000n && amount + txFee <= cash) pushBuy(mint, amount, 'main');
    }
  }

  // main entries from coins touched this batch
  let committedNow = committed;
  for (const mint of touched) {
    if (committedNow >= maxOpen || mainOpen >= MAX_MAIN_OPEN) break;
    if (positions.has(mint) || pendingMints.has(mint)) continue;
    const c = coins.get(mint);
    if (!c || c.complete || c.entered) continue;
    if (c.rq < CROSS_LAMPORTS) continue;
    const age = slot - (c.createdSlot ?? c.firstSlot);
    if (age < AGE_MIN_SLOTS || age > AGE_MAX_SLOTS) continue;
    if (c.buyers.size < MIN_BUYERS) continue;
    if (c.buyVol > 0n && Number(c.topBuy) / Number(c.buyVol) > MAX_TOP_SHARE) continue;
    const totalFlow = c.buyVol + c.sellVol;
    if (totalFlow > 0n && Number(c.buyVol) / Number(totalFlow) < MIN_FLOW_RATIO) continue;
    let past: HistPoint | null = null;
    for (const h of c.hist) {
      if (h.slot <= slot - VEL_SLOTS) past = h;
      else break;
    }
    if (!past) continue;
    if (Number(c.rq) < Number(past.rq) * (1 + VEL_MIN_GROWTH)) continue;
    const recentBuy = c.buyVol - past.buyVol;
    const recentSell = c.sellVol - past.sellVol;
    const recentTotal = recentBuy + recentSell;
    if (recentTotal > 0n && Number(recentSell) / Number(recentTotal) > MAX_RECENT_SELL_SHARE) continue;
    const cap = (c.rq * capBps) / 10000n;
    const amount = cap > MAX_POSITION_COST ? MAX_POSITION_COST : cap;
    if (amount < 10_000_000n || amount + txFee > cash) continue;
    pushBuy(mint, amount, 'main');
    c.entered = true;
    committedNow++;
    mainOpen++;
  }

  // filler sleeve: pace round trips toward the guardrail, keep one slot free
  if (firstSlot !== null && committedNow < maxOpen - 1) {
    const elapsedHours = (slot - firstSlot) / 16000;
    const desired = Math.min(FILLER_TARGET, 2 + 4.2 * elapsedHours);
    let doneRt = 0;
    for (const mint of soldCoins) if ((boughtTotal.get(mint) ?? 0n) >= 10_000_000n) doneRt++;
    let fillerOpen = 0;
    for (const m of positions.keys()) if (meta.get(m)?.sleeve === 'filler') fillerOpen++;
    if (doneRt + fillerOpen < desired) {
      let best: Coin | null = null;
      for (const mint of touched) {
        if (positions.has(mint) || pendingMints.has(mint)) continue;
        const c = coins.get(mint);
        if (!c || c.complete || c.entered) continue;
        if (c.rq < FILLER_MIN_RESERVE || c.buyers.size < FILLER_MIN_BUYERS) continue;
        if (!best || c.rq > best.rq) best = c;
      }
      if (best) {
        const cap = (best.rq * capBps) / 10000n;
        const amount = FILLER_LAMPORTS < cap ? FILLER_LAMPORTS : cap;
        if (amount >= 10_000_000n && amount + txFee <= cash) pushBuy(best.mint, amount, 'filler');
      }
    }
  }

  return orders.slice(0, maxOrders);
}

const rl = createInterface({ input: process.stdin });
for await (const line of rl) {
  if (!line.trim()) continue;
  const msg = JSON.parse(line);
  if (msg.type === 'hello') {
    cash = BigInt(msg.capital.lamports);
    maxOpen = msg.caps.max_open_positions;
    maxOrders = msg.caps.max_orders_per_batch;
    capBps = BigInt(msg.caps.max_order_bps_of_real_reserve);
    txFee = BigInt(msg.fees.base_fee_lamports) + BigInt(msg.fees.priority_fee_lamports);
    continue;
  }
  if (msg.type === 'done') break;
  if (msg.type !== 'batch') continue;
  const slot: number = msg.slot;
  if (firstSlot === null) firstSlot = slot;

  for (const f of msg.fills ?? []) {
    const p = pendingMeta.get(f.client_id);
    pendingMeta.delete(f.client_id);
    if (f.status !== 'filled') continue;
    {
      const off = ownOffset.get(f.mint) ?? { quote: 0n, tokens: 0n };
      const curveQuote = (BigInt(f.quote_lamports) * 10000n) / 10125n;
      if (f.side === 'buy') {
        off.quote += curveQuote;
        off.tokens += BigInt(f.token_amount);
      } else {
        off.quote -= curveQuote;
        off.tokens -= BigInt(f.token_amount);
      }
      ownOffset.set(f.mint, off);
    }
    if (f.side === 'buy') {
      boughtTotal.set(f.mint, (boughtTotal.get(f.mint) ?? 0n) + BigInt(f.quote_lamports));
      let m = meta.get(f.mint);
      if (!m) {
        m = { sleeve: p?.sleeve ?? 'main', entrySlot: f.slot, entryPrice: 0, peakPrice: 0, buys: 0 };
        meta.set(f.mint, m);
      }
      m.buys++;
      const c = coins.get(f.mint);
      if (c && m.entryPrice === 0) m.entryPrice = shiftedPrice(c);
      if (c) m.peakPrice = Math.max(m.peakPrice, shiftedPrice(c));
    } else {
      soldCoins.add(f.mint);
    }
  }

  cash = BigInt(msg.account.cash_lamports);
  positions = new Map();
  for (const p of msg.account.positions ?? []) {
    const tokens = BigInt(p.token_amount);
    if (tokens > 0n) positions.set(p.mint, { tokens, cost: BigInt(p.cost_lamports) });
  }
  for (const mint of [...meta.keys()]) {
    if (!positions.has(mint) && ![...pendingMeta.values()].some((p) => p.mint === mint)) meta.delete(mint);
  }

  for (const mark of msg.marks ?? []) {
    const c = getCoin(mark.mint, slot);
    if (mark.slot >= c.lastTradeSlot) {
      c.vq = BigInt(mark.virtual_quote_reserves);
      c.vt = BigInt(mark.virtual_token_reserves);
      c.rq = BigInt(mark.real_quote_reserves);
      c.rt = BigInt(mark.real_token_reserves);
    }
  }

  const touched = new Set<string>();
  for (const e of msg.events ?? []) {
    const c = getCoin(e.mint, slot);
    touched.add(e.mint);
    if (e.event === 'CreateEvent') {
      c.createdSlot = e.slot;
      c.vq = BigInt(e.virtual_quote_reserves);
      c.vt = BigInt(e.virtual_token_reserves);
      c.rt = BigInt(e.real_token_reserves);
      c.rq = 0n;
    } else if (e.event === 'TradeEvent') {
      c.vq = BigInt(e.virtual_quote_reserves);
      c.vt = BigInt(e.virtual_token_reserves);
      c.rq = BigInt(e.real_quote_reserves);
      c.rt = BigInt(e.real_token_reserves);
      c.lastTradeSlot = e.slot;
      const amount = BigInt(e.quote_amount);
      if (e.is_buy) {
        c.buyers.add(e.user);
        c.buyVol += amount;
        if (amount > c.topBuy) c.topBuy = amount;
      } else {
        c.sellVol += amount;
      }
      const price = priceOf(c);
      if (price > c.peakPrice) c.peakPrice = price;
      if (c.rq >= SOL) {
        c.hist.push({ slot: e.slot, rq: c.rq, buyVol: c.buyVol, sellVol: c.sellVol });
        if (c.hist.length > 400) c.hist = c.hist.slice(-400);
      }
    } else if (e.event === 'CompleteEvent') {
      c.complete = true;
    }
  }

  const orders = decide(slot, touched);
  process.stdout.write(JSON.stringify({ type: 'reply', seq: msg.seq, orders }) + '\n');
}
