// Nonogram solver v4: flat-transition line DP, propagation, cell+block probing,
// iterative block-branching DFS, work budgeting.
import { mkdirSync, readdirSync, readFileSync, writeFileSync, existsSync } from 'node:fs';
import { join } from 'node:path';

const IN = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

function parsePuzzle(text) {
  const lines = text.split('\n').map(s => s.trim()).filter(s => s.length > 0);
  const [W, H] = lines[0].split(/\s+/).map(Number);
  const clue = (l) => (l === '0' ? [] : l.split(/\s+/).map(Number).filter(n => n > 0));
  const rows = [], cols = [];
  for (let y = 0; y < H; y++) rows.push(clue(lines[1 + y] ?? '0'));
  for (let x = 0; x < W; x++) cols.push(clue(lines[1 + H + x] ?? '0'));
  return { W, H, rows, cols };
}

// Line automaton: state (j,r) at index off[j]+r (r=0..b[j]); state (k,0) at off[k].
// nextF[s]/nextE[s]: state after a filled/empty cell, or -1.
function makeLine(blocks) {
  const k = blocks.length;
  const off = new Int32Array(k + 1);
  for (let j = 0; j < k; j++) off[j + 1] = off[j] + blocks[j] + 1;
  const S = off[k] + 1;
  const nextF = new Int32Array(S).fill(-1), nextE = new Int32Array(S).fill(-1);
  for (let j = 0; j < k; j++) {
    const o = off[j], bj = blocks[j];
    nextE[o] = o; nextF[o] = o + 1;
    for (let r = 1; r < bj; r++) nextF[o + r] = o + r + 1;
    nextE[o + bj] = off[j + 1];
  }
  nextE[off[k]] = off[k];
  const accept = [off[k]];
  if (k > 0) accept.push(off[k - 1] + blocks[k - 1]);
  return { b: Int32Array.from(blocks), k, off, S, nextF, nextE, accept };
}

class Puzzle {
  constructor(p) {
    this.W = p.W; this.H = p.H; this.N = p.W * p.H;
    this.rowLines = p.rows.map(makeLine);
    this.colLines = p.cols.map(makeLine);
    this.lines = this.rowLines.concat(this.colLines);
    this.nLines = this.H + this.W;
    let maxL = Math.max(p.W, p.H), maxS = 1;
    for (const L of this.lines) maxS = Math.max(maxS, L.S);
    this.maxL = maxL; this.maxS = maxS;
    this.F = new Float64Array((maxL + 1) * maxS);
    this.B = new Float64Array((maxL + 1) * maxS);
    this.active = new Int32Array((maxL + 1) * maxS);
    this.activeCnt = new Int32Array(maxL + 1);
    this.stamp = new Int32Array(maxS);
    this.stampGen = 0;
    this.actStamp = new Int32Array((maxL + 1) * maxS);
    this.actGen = 0;
    this.dpGen = 0;
    this.cells = new Int8Array(maxL);
    this.marg = new Float64Array(maxL);
    this.forced = new Int8Array(maxL);
    this.wf = new Float64Array(maxL);
    this.we = new Float64Array(maxL);
    this.cf = new Float64Array(maxL);
    this.ce = new Float64Array(maxL);
    this.locked = new Uint8Array(maxL);
    this.lineLog = new Float64Array(this.nLines).fill(1e9);
    this.rowMarg = new Float64Array(this.N).fill(0.5);
    this.colMarg = new Float64Array(this.N).fill(0.5);
    this.work = 0;
    this.queue = new Int32Array(this.nLines * 2);
    this.inq = new Uint8Array(this.nLines);
  }
  extract(grid, li) {
    const { W, H } = this;
    if (li < H) { const y = li; for (let x = 0; x < W; x++) this.cells[x] = grid[y * W + x]; return W; }
    const x = li - H; for (let y = 0; y < H; y++) this.cells[y] = grid[y * W + x]; return H;
  }
  cellIndex(li, p) { return li < this.H ? li * this.W + p : p * this.W + (li - this.H); }
  // DP over this.cells[0..L). Sets marg[]/forced[]. Counts>0 gives exact feasibility.
  // Active-state lists: only forward-reachable states are iterated.
  solveDP(line, L) {
    const { S, nextF, nextE, accept } = line;
    const F = this.F, B = this.B, cells = this.cells;
    const active = this.active, activeCnt = this.activeCnt, stamp = this.stamp, actStamp = this.actStamp;
    this.work += (L + 1) * S;
    const dpGen = ++this.actGen; this.dpGen = dpGen;
    F[0] = 1;
    active[0] = 0; activeCnt[0] = 1; actStamp[0] = dpGen;
    for (let p = 0; p < L; p++) {
      const c = cells[p], canF = c !== 2, canE = c !== 1;
      const fp = p * S, fn = (p + 1) * S;
      const gen = ++this.stampGen;
      let nc = 0;
      const cnt = activeCnt[p];
      for (let ai = 0; ai < cnt; ai++) {
        const s = active[fp + ai];
        const v = F[fp + s];
        if (canF) { const t = nextF[s]; if (t >= 0) { if (stamp[t] !== gen) { stamp[t] = gen; active[fn + nc++] = t; F[fn + t] = v; actStamp[fn + t] = dpGen; } else F[fn + t] += v; } }
        if (canE) { const t = nextE[s]; if (t >= 0) { if (stamp[t] !== gen) { stamp[t] = gen; active[fn + nc++] = t; F[fn + t] = v; actStamp[fn + t] = dpGen; } else F[fn + t] += v; } }
      }
      activeCnt[p + 1] = nc;
      if (nc === 0) return { ok: false, log: -1e18 };
    }
    const fL = L * S;
    let total = 0;
    for (const a of accept) if (actStamp[fL + a] === dpGen) total += F[fL + a];
    if (!(total > 0)) return { ok: false, log: -1e18 };
    for (let ai = 0; ai < activeCnt[L]; ai++) B[fL + active[fL + ai]] = 0;
    for (const a of accept) B[fL + a] = 1;
    for (let p = L - 1; p >= 0; p--) {
      const c = cells[p], canF = c !== 2, canE = c !== 1;
      const bp = p * S, bn = (p + 1) * S;
      const cnt = activeCnt[p];
      for (let ai = 0; ai < cnt; ai++) {
        const s = active[bp + ai];
        let v = 0;
        if (canF) { const t = nextF[s]; if (t >= 0) v += B[bn + t]; }
        if (canE) { const t = nextE[s]; if (t >= 0) v += B[bn + t]; }
        B[bp + s] = v;
      }
    }
    const marg = this.marg, forced = this.forced;
    for (let p = 0; p < L; p++) {
      const c = cells[p];
      if (c === 1) { marg[p] = 1; forced[p] = 1; continue; }
      if (c === 2) { marg[p] = 0; forced[p] = 2; continue; }
      const fp = p * S, bn = (p + 1) * S;
      let fc = 0, fFeas = 0, eFeas = 0;
      const cnt = activeCnt[p];
      for (let ai = 0; ai < cnt; ai++) {
        const s = active[fp + ai];
        const fv = F[fp + s];
        const tf = nextF[s];
        if (tf >= 0 && B[bn + tf] > 0) { fFeas = 1; fc += fv * B[bn + tf]; }
        const te = nextE[s];
        if (te >= 0 && B[bn + te] > 0) eFeas = 1;
      }
      marg[p] = fc / total;
      forced[p] = !fFeas ? 2 : (!eFeas ? 1 : 0);
    }
    return { ok: true, log: Math.log(total) };
  }
  blockStarts(line, L) {
    const { b, k, off, S } = line;
    const F = this.F, B = this.B, actStamp = this.actStamp, dpGen = this.dpGen;
    const out = [];
    for (let j = 0; j < k; j++) {
      const o = off[j], starts = [];
      for (let p = 0; p + b[j] <= L; p++) if (this.cells[p] !== 2 && actStamp[p * S + o] === dpGen && F[p * S + o] > 0 && actStamp[(p + 1) * S + o + 1] === dpGen && B[(p + 1) * S + o + 1] > 0) starts.push(p);
      out.push(starts);
    }
    return out;
  }
  propagate(grid, seeds, budget, maxSolves = Infinity) {
    const { W, H, nLines } = this;
    const q = this.queue, inq = this.inq;
    let qh = 0, qt = 0, solves = 0;
    const push = (li) => {
      if (inq[li]) return;
      if (qt >= q.length) { q.copyWithin(0, qh, qt); qt -= qh; qh = 0; }
      inq[li] = 1; q[qt++] = li;
    };
    if (seeds === null) for (let i = 0; i < nLines; i++) push(i);
    else for (const s of seeds) push(s);
    while (qh < qt) {
      if (this.work > budget) { while (qh < qt) inq[q[qh++]] = 0; return -1; }
      if (solves >= maxSolves) { while (qh < qt) inq[q[qh++]] = 0; return -2; }
      solves++;
      const li = q[qh++]; inq[li] = 0;
      const L = this.extract(grid, li);
      const r = this.solveDP(this.lines[li], L);
      if (!r.ok) { this.badLine = li; while (qh < qt) inq[q[qh++]] = 0; return 0; }
      this.lineLog[li] = r.log;
      const isRow = li < H;
      for (let p = 0; p < L; p++) {
        const gi = this.cellIndex(li, p);
        if (isRow) this.rowMarg[gi] = this.marg[p]; else this.colMarg[gi] = this.marg[p];
        if (grid[gi] === 0 && this.forced[p] !== 0) {
          grid[gi] = this.forced[p];
          if (this.prov) this.prov[gi] = li;
          push(isRow ? H + (gi % W) : (gi / W) | 0);
        }
      }
    }
    return 1;
  }
  unknowns(grid) { let n = 0; for (let i = 0; i < this.N; i++) if (grid[i] === 0) n++; return n; }
  verify(grid) {
    const { W, H } = this;
    const chk = (get, len, blocks) => {
      let bi = 0, run = 0;
      for (let i = 0; i < len; i++) {
        if (get(i) === 1) run++;
        else if (run > 0) { if (bi >= blocks.length || blocks[bi] !== run) return false; bi++; run = 0; }
      }
      if (run > 0) { if (bi >= blocks.length || blocks[bi] !== run) return false; bi++; }
      return bi === blocks.length;
    };
    for (let y = 0; y < H; y++) if (!chk(x => grid[y * W + x], W, this.rowLines[y].b)) return false;
    for (let x = 0; x < W; x++) if (!chk(y => grid[y * W + x], H, this.colLines[x].b)) return false;
    return true;
  }
  snapshotLogs() { return { ll: this.lineLog.slice(), rm: this.rowMarg.slice(), cm: this.colMarg.slice() }; }
  restoreLogs(s) { this.lineLog.set(s.ll); this.rowMarg.set(s.rm); this.colMarg.set(s.cm); }
  // Weighted DP: wf/we per position (this.wf/this.we). Sets marg[] to filled marginals.
  solveWeighted(line, L) {
    const { S, nextF, nextE, accept } = line;
    const F = this.F, B = this.B, wf = this.wf, we = this.we;
    const active = this.active, activeCnt = this.activeCnt, stamp = this.stamp;
    this.work += (L + 1) * S;
    F[0] = 1;
    active[0] = 0; activeCnt[0] = 1;
    for (let p = 0; p < L; p++) {
      const fp = p * S, fn = (p + 1) * S, wfp = wf[p], wep = we[p];
      const gen = ++this.stampGen;
      let nc = 0, sum = 0;
      const cnt = activeCnt[p];
      for (let ai = 0; ai < cnt; ai++) {
        const s = active[fp + ai];
        const v = F[fp + s];
        if (wfp > 0) { const t = nextF[s]; if (t >= 0) { if (stamp[t] !== gen) { stamp[t] = gen; active[fn + nc++] = t; F[fn + t] = v * wfp; } else F[fn + t] += v * wfp; } }
        if (wep > 0) { const t = nextE[s]; if (t >= 0) { if (stamp[t] !== gen) { stamp[t] = gen; active[fn + nc++] = t; F[fn + t] = v * wep; } else F[fn + t] += v * wep; } }
      }
      activeCnt[p + 1] = nc;
      for (let ai = 0; ai < nc; ai++) sum += F[fn + active[fn + ai]];
      if (sum > 0) { const inv = 1 / sum; for (let ai = 0; ai < nc; ai++) F[fn + active[fn + ai]] *= inv; }
    }
    const fL = L * S;
    for (let ai = 0; ai < activeCnt[L]; ai++) B[fL + active[fL + ai]] = 0;
    for (const a of accept) B[fL + a] = 1;
    for (let p = L - 1; p >= 0; p--) {
      const bp = p * S, bn = (p + 1) * S, wfp = wf[p], wep = we[p];
      let sum = 0;
      const cnt = activeCnt[p];
      for (let ai = 0; ai < cnt; ai++) {
        const s = active[bp + ai];
        let v = 0;
        const tf = nextF[s]; if (tf >= 0 && wfp > 0) v += wfp * B[bn + tf];
        const te = nextE[s]; if (te >= 0 && wep > 0) v += wep * B[bn + te];
        B[bp + s] = v; sum += v;
      }
      if (sum > 0) { const inv = 1 / sum; for (let ai = 0; ai < cnt; ai++) B[bp + active[bp + ai]] *= inv; }
    }
    const marg = this.marg;
    for (let p = 0; p < L; p++) {
      const fp = p * S, bn = (p + 1) * S, wfp = wf[p], wep = we[p];
      let fc = 0, ec = 0;
      const cnt = activeCnt[p];
      for (let ai = 0; ai < cnt; ai++) {
        const s = active[fp + ai];
        const fv = F[fp + s];
        const tf = nextF[s]; if (tf >= 0) fc += fv * wfp * B[bn + tf];
        const te = nextE[s]; if (te >= 0) ec += fv * wep * B[bn + te];
      }
      marg[p] = (fc + ec) > 0 ? fc / (fc + ec) : 0.5;
    }
  }
  // Min-cost DP for local search: this.cells holds assignment (1/2), this.locked 1 if locked.
  // Sets cf[]/ce[] (min flips with cell filled/empty), returns line cost.
  minCost(line, L) {
    const { S, nextF, nextE, accept } = line;
    const F = this.F, B = this.B, cells = this.cells, locked = this.locked;
    const active = this.active, activeCnt = this.activeCnt, stamp = this.stamp, actStamp = this.actStamp;
    this.work += (L + 1) * S;
    const INF = 1e9;
    const mcGen = ++this.actGen;
    F[0] = 0;
    active[0] = 0; activeCnt[0] = 1; actStamp[0] = mcGen;
    for (let p = 0; p < L; p++) {
      const fp = p * S, fn = (p + 1) * S;
      const cF = cells[p] === 1 ? 0 : (locked[p] ? INF : 1);
      const cE = cells[p] === 2 ? 0 : (locked[p] ? INF : 1);
      const gen = ++this.stampGen;
      let nc = 0;
      const cnt = activeCnt[p];
      for (let ai = 0; ai < cnt; ai++) {
        const s = active[fp + ai];
        const v = F[fp + s];
        const tf = nextF[s];
        if (tf >= 0) { const nv = v + cF; if (stamp[tf] !== gen) { stamp[tf] = gen; active[fn + nc++] = tf; F[fn + tf] = nv; actStamp[fn + tf] = mcGen; } else if (nv < F[fn + tf]) F[fn + tf] = nv; }
        const te = nextE[s];
        if (te >= 0) { const nv = v + cE; if (stamp[te] !== gen) { stamp[te] = gen; active[fn + nc++] = te; F[fn + te] = nv; actStamp[fn + te] = mcGen; } else if (nv < F[fn + te]) F[fn + te] = nv; }
      }
      activeCnt[p + 1] = nc;
    }
    const fL = L * S;
    let total = INF;
    for (let ai = 0; ai < activeCnt[L]; ai++) B[fL + active[fL + ai]] = INF;
    for (const a of accept) { B[fL + a] = 0; if (actStamp[fL + a] === mcGen && F[fL + a] < total) total = F[fL + a]; }
    for (let p = L - 1; p >= 0; p--) {
      const bp = p * S, bn = (p + 1) * S;
      const cF = cells[p] === 1 ? 0 : (locked[p] ? INF : 1);
      const cE = cells[p] === 2 ? 0 : (locked[p] ? INF : 1);
      const cnt = activeCnt[p];
      for (let ai = 0; ai < cnt; ai++) {
        const s = active[bp + ai];
        let v = INF;
        const tf = nextF[s]; if (tf >= 0) { const nv = cF + B[bn + tf]; if (nv < v) v = nv; }
        const te = nextE[s]; if (te >= 0) { const nv = cE + B[bn + te]; if (nv < v) v = nv; }
        B[bp + s] = v;
      }
    }
    for (let p = 0; p < L; p++) {
      const fp = p * S, bn = (p + 1) * S;
      const cF = cells[p] === 1 ? 0 : (locked[p] ? INF : 1);
      const cE = cells[p] === 2 ? 0 : (locked[p] ? INF : 1);
      let cf = INF, ce = INF;
      const cnt = activeCnt[p];
      for (let ai = 0; ai < cnt; ai++) {
        const s = active[fp + ai];
        const fv = F[fp + s];
        if (fv >= INF) continue;
        const tf = nextF[s]; if (tf >= 0) { const nv = fv + cF + B[bn + tf]; if (nv < cf) cf = nv; }
        const te = nextE[s]; if (te >= 0) { const nv = fv + cE + B[bn + te]; if (nv < ce) ce = nv; }
      }
      this.cf[p] = cf; this.ce[p] = ce;
    }
    return total;
  }
}

// ---------- probing (cell probing, sweep batches) ----------
function probe(P, grid, budget, impacts, batchCap, trialCap, focus = null) {
  const { W, H, N } = P;
  impacts.fill(-1);
  let snap = P.snapshotLogs();
  let provSnap = P.prov ? P.prov.slice() : null;
  const probed = new Uint8Array(N);
  let sweepProgress = true;
  while (sweepProgress) {
    sweepProgress = false;
    probed.fill(0);
    // one sweep: batches in promise order until all unknown cells probed once
    for (;;) {
      if (P.work > budget) return -1;
      const cand = [];
      for (let i = 0; i < N; i++) if (grid[i] === 0 && !probed[i]) {
        const y = (i / W) | 0, x = i % W;
        cand.push([P.lineLog[y] + P.lineLog[H + x] - (focus && focus[i] ? 1e9 : 0), i]);
      }
      if (cand.length === 0) break;
      cand.sort((a, b) => a[0] - b[0] || a[1] - b[1]);
      const limit = Math.min(cand.length, batchCap);
      let batchProgress = false;
      for (let ci = 0; ci < limit; ci++) {
        if (P.work > budget) return -1;
        const i = cand[ci][1];
        probed[i] = 1;
        if (grid[i] !== 0) continue;
        const y = (i / W) | 0, x = i % W;
        const g1 = grid.slice(); g1[i] = 1;
        const r1 = P.propagate(g1, [y, H + x], budget, trialCap);
        P.restoreLogs(snap); if (provSnap) P.prov.set(provSnap);
        if (r1 === -1) return -1;
        if (r1 === 0) {
          grid[i] = 2;
          const rr = P.propagate(grid, [y, H + x], budget);
          if (rr === 0) return 0; if (rr === -1) return -1;
          snap = P.snapshotLogs(); if (P.prov) provSnap = P.prov.slice(); impacts[i] = 1e6; batchProgress = true; continue;
        }
        const g2 = grid.slice(); g2[i] = 2;
        const r2 = P.propagate(g2, [y, H + x], budget, trialCap);
        P.restoreLogs(snap); if (provSnap) P.prov.set(provSnap);
        if (r2 === -1) return -1;
        if (r2 === 0) {
          grid[i] = 1;
          const rr = P.propagate(grid, [y, H + x], budget);
          if (rr === 0) return 0; if (rr === -1) return -1;
          snap = P.snapshotLogs(); if (P.prov) provSnap = P.prov.slice(); impacts[i] = 1e6; batchProgress = true; continue;
        }
        let s1 = 0, s2 = 0, agree = 0;
        const agreeCells = [];
        for (let t = 0; t < N; t++) {
          if (grid[t] !== 0) continue;
          if (g1[t] !== 0) s1++;
          if (g2[t] !== 0) s2++;
          if (g1[t] !== 0 && g1[t] === g2[t]) { grid[t] = g1[t]; agreeCells.push(t); agree++; }
        }
        impacts[i] = s1 + s2;
        if (agree > 0) {
          batchProgress = true;
          const seeds = new Set();
          for (const t of agreeCells) { seeds.add((t / W) | 0); seeds.add(H + (t % W)); }
          const rr = P.propagate(grid, [...seeds], budget);
          if (rr === 0) return 0; if (rr === -1) return -1;
          snap = P.snapshotLogs(); if (P.prov) provSnap = P.prov.slice();
        }
      }
      if (batchProgress) { sweepProgress = true; break; } // restart sweep with fresh ordering
      if (limit >= cand.length) break;
    }
  }
  return 1;
}

// ---------- block-start probing ----------
// For constrained lines: trial each feasible start of a block; cells settled
// the same way in every surviving trial are forced. Returns 1/0/-1.
function blockProbe(P, grid, budget, maxLines, trialCap) {
  const { W, H, N } = P;
  let snap = P.snapshotLogs();
  let provSnap = P.prov ? P.prov.slice() : null;
  let anyProgress = true;
  let rounds = 0;
  while (anyProgress && rounds < 6) {
    rounds++;
    anyProgress = false;
    // lines sorted by log count ascending, only those with unknowns
    const order = [];
    for (let li = 0; li < P.nLines; li++) order.push([P.lineLog[li], li]);
    order.sort((a, b) => a[0] - b[0] || a[1] - b[1]);
    let linesDone = 0;
    for (const [, li] of order) {
      if (P.work > budget) return -1;
      if (linesDone >= maxLines) break;
      const line = P.lines[li];
      const L = P.extract(grid, li);
      let hasU = false;
      for (let p = 0; p < L; p++) if (P.cells[p] === 0) { hasU = true; break; }
      if (!hasU) continue;
      const r = P.solveDP(line, L);
      if (!r.ok) return 0;
      P.lineLog[li] = r.log;
      const starts = P.blockStarts(line, L);
      linesDone++;
      for (let bj = 0; bj < line.k; bj++) {
        const bs = starts[bj];
        if (bs.length < 2 || bs.length > 12) continue;
        if (P.work > budget) return -1;
        // trial each start
        let agreeGrid = null, survivors = 0, dead = false;
        for (const s of bs) {
          const gg = grid.slice();
          const seeds = [li];
          const set = (p, v) => { const gi = P.cellIndex(li, p); if (gg[gi] === 0) { gg[gi] = v; seeds.push(li < H ? H + (gi % W) : (gi / W) | 0); } };
          for (let p = s; p < s + line.b[bj]; p++) set(p, 1);
          if (s > 0) set(s - 1, 2);
          if (s + line.b[bj] < L) set(s + line.b[bj], 2);
          const tr = P.propagate(gg, seeds, budget, trialCap);
          P.restoreLogs(snap); if (provSnap) P.prov.set(provSnap);
          if (tr === -1) return -1;
          if (tr === 0) continue;
          survivors++;
          if (agreeGrid === null) agreeGrid = gg;
          else for (let t = 0; t < N; t++) if (agreeGrid[t] !== gg[t]) agreeGrid[t] = 0;
        }
        if (survivors === 0) return 0;
        if (agreeGrid) {
          const seeds = new Set();
          let changed = 0;
          for (let t = 0; t < N; t++) if (grid[t] === 0 && agreeGrid[t] !== 0) { grid[t] = agreeGrid[t]; changed++; seeds.add((t / W) | 0); seeds.add(H + (t % W)); }
          if (changed > 0) {
            anyProgress = true;
            const rr = P.propagate(grid, [...seeds], budget);
            if (rr === 0) return 0; if (rr === -1) return -1;
            snap = P.snapshotLogs(); if (P.prov) provSnap = P.prov.slice();
            break; // restart line scan with fresh logs
          }
        }
      }
      if (anyProgress) break;
    }
  }
  return 1;
}

// ---------- belief propagation ----------
function sigmoid(x) { return x >= 0 ? 1 / (1 + Math.exp(-x)) : Math.exp(x) / (1 + Math.exp(x)); }
function beliefProp(P, grid, budget, maxRounds, reinf = 0, reinfStart = 30, initMsgs = null) {
  const { W, H, N } = P;
  const rowMsg = initMsgs ? initMsgs.rowMsg.slice() : new Float64Array(N);
  const colMsg = initMsgs ? initMsgs.colMsg.slice() : new Float64Array(N);
  for (let i = 0; i < N; i++) {
    if (grid[i] === 1) { rowMsg[i] = 12.5; colMsg[i] = 12.5; }
    else if (grid[i] === 2) { rowMsg[i] = -12.5; colMsg[i] = -12.5; }
  }
  const DAMP = 0.5;
  let truncated = false;
  for (let round = 0; round < maxRounds; round++) {
    if (P.work > budget) { truncated = true; break; }
    let maxChange = 0;
    // rows
    for (let y = 0; y < H; y++) {
      for (let x = 0; x < W; x++) {
        const i = y * W + x;
        if (grid[i] === 1) { P.wf[x] = 1; P.we[x] = 0; }
        else if (grid[i] === 2) { P.wf[x] = 0; P.we[x] = 1; }
        else { const s = sigmoid(colMsg[i]); P.wf[x] = s; P.we[x] = 1 - s; }
      }
      P.solveWeighted(P.rowLines[y], W);
      for (let x = 0; x < W; x++) {
        const i = y * W + x;
        if (grid[i] !== 0) continue;
        const m = Math.min(1 - 1e-9, Math.max(1e-9, P.marg[x]));
        let nm = Math.log(m / (1 - m)) - colMsg[i];
        nm = Math.max(-25, Math.min(25, nm));
        const upd = rowMsg[i] + DAMP * (nm - rowMsg[i]);
        maxChange = Math.max(maxChange, Math.abs(upd - rowMsg[i]));
        rowMsg[i] = upd;
      }
    }
    // cols
    for (let x = 0; x < W; x++) {
      for (let y = 0; y < H; y++) {
        const i = y * W + x;
        if (grid[i] === 1) { P.wf[y] = 1; P.we[y] = 0; }
        else if (grid[i] === 2) { P.wf[y] = 0; P.we[y] = 1; }
        else { const s = sigmoid(rowMsg[i]); P.wf[y] = s; P.we[y] = 1 - s; }
      }
      P.solveWeighted(P.colLines[x], H);
      for (let y = 0; y < H; y++) {
        const i = y * W + x;
        if (grid[i] !== 0) continue;
        const m = Math.min(1 - 1e-9, Math.max(1e-9, P.marg[y]));
        let nm = Math.log(m / (1 - m)) - rowMsg[i];
        nm = Math.max(-25, Math.min(25, nm));
        const upd = colMsg[i] + DAMP * (nm - colMsg[i]);
        maxChange = Math.max(maxChange, Math.abs(upd - colMsg[i]));
        colMsg[i] = upd;
      }
    }
    if (reinf > 0 && round >= reinfStart) {
      for (let i = 0; i < N; i++) if (grid[i] === 0) {
        const b = rowMsg[i] + colMsg[i];
        rowMsg[i] = Math.max(-25, Math.min(25, rowMsg[i] + reinf * b * 0.5));
        colMsg[i] = Math.max(-25, Math.min(25, colMsg[i] + reinf * b * 0.5));
      }
    }
    if (reinf === 0 && maxChange < 1e-4) break;
    if (reinf > 0 && round >= reinfStart + 60 && maxChange < 5e-4) break;
  }
  const beliefs = new Float64Array(N);
  for (let i = 0; i < N; i++) beliefs[i] = grid[i] === 1 ? 25 : grid[i] === 2 ? -25 : rowMsg[i] + colMsg[i];
  beliefs.msgs = { rowMsg, colMsg };
  beliefs.truncated = truncated;
  return beliefs;
}

// ---------- local search ----------
function lineCostOf(P, A, lockedGrid, li) {
  const L = P.extract(A, li);
  for (let p = 0; p < L; p++) P.locked[p] = lockedGrid[P.cellIndex(li, p)] !== 0 ? 1 : 0;
  return P.minCost(P.lines[li], L);
}
// Optimal completion of a line under min-flips (DP traceback); returns Int8Array of values.
function lineRepair(P, A, grid, li) {
  const L = P.extract(A, li);
  for (let p = 0; p < L; p++) P.locked[p] = grid[P.cellIndex(li, p)] !== 0 ? 1 : 0;
  const line = P.lines[li];
  P.minCost(line, L);
  const { S, nextF, nextE } = line;
  const B = P.B, cells = P.cells, locked = P.locked;
  const INF = 1e9;
  const out = new Int8Array(L);
  let s = 0;
  for (let p = 0; p < L; p++) {
    const bn = (p + 1) * S;
    const cF = cells[p] === 1 ? 0 : (locked[p] ? INF : 1);
    const cE = cells[p] === 2 ? 0 : (locked[p] ? INF : 1);
    const tf = nextF[s], te = nextE[s];
    const vF = tf >= 0 ? cF + B[bn + tf] : INF;
    const vE = te >= 0 ? cE + B[bn + te] : INF;
    const chooseF = vF < vE ? true : vE < vF ? false : cells[p] === 1;
    out[p] = chooseF ? 1 : 2;
    s = chooseF ? tf : te;
  }
  return out;
}
function localSearch(P, grid, beliefs, budget, seed, tempScale = 1) {
  const { W, H, N } = P;
  rngState = seed;
  const startWork = P.work;
  const temp = () => (0.08 + 1.3 * Math.max(0, 1 - (P.work - startWork) / Math.max(1, budget - startWork))) * tempScale;
  const A = new Int8Array(N);
  const initA = (perturb) => {
    for (let i = 0; i < N; i++) {
      A[i] = grid[i] !== 0 ? grid[i] : (beliefs[i] >= 0 ? 1 : 2);
      if (perturb && grid[i] === 0 && rnd() < perturb) A[i] = A[i] === 1 ? 2 : 1;
    }
  };
  const costs = new Float64Array(P.nLines);
  let E = 0;
  const recomputeAll = () => { E = 0; for (let li = 0; li < P.nLines; li++) { costs[li] = lineCostOf(P, A, grid, li); E += costs[li]; } };
  initA(0); recomputeAll();
  let bestA = A.slice(), bestE = E;
  const perturbViolated = (count) => {
    const cellsSet = [];
    for (let li = 0; li < P.nLines; li++) if (costs[li] > 0) {
      const L = li < H ? W : H;
      for (let p = 0; p < L; p++) { const gi = P.cellIndex(li, p); if (grid[gi] === 0) cellsSet.push(gi); }
    }
    for (let t = 0; t < count && cellsSet.length; t++) {
      const gi = cellsSet[(rnd() * cellsSet.length) | 0];
      A[gi] = A[gi] === 1 ? 2 : 1;
    }
  };
  const lastFlip = new Int32Array(N).fill(-1000000);
  let iter = 0, sinceImprove = 0, restarts = 0;
  const violated = [];
  while (P.work < budget) {
    if (E === 0) { if (P.verify(A)) return { grid: A.slice(), E: 0 }; }
    iter++; sinceImprove++;
    // pick violated line weighted by cost
    violated.length = 0;
    let tot = 0;
    for (let li = 0; li < P.nLines; li++) if (costs[li] > 0) { violated.push(li); tot += costs[li]; }
    if (violated.length === 0) break;
    let pick = rnd() * tot, li = violated[0];
    for (const v of violated) { pick -= costs[v]; if (pick <= 0) { li = v; break; } }
    if (E <= 16 && rnd() < 0.3) {
      // rectangle cycle move: flip 4 corners (r1,c1),(r1,c2),(r2,c1),(r2,c2);
      // anchored at a violated line half the time
      let done = false;
      for (let t = 0; t < 24 && !done; t++) {
        let r1, r2, c1, c2;
        if (t % 2 === 0 && violated.length) {
          const vli = violated[(rnd() * violated.length) | 0];
          if (vli >= H) { c1 = vli - H; r1 = (rnd() * H) | 0; r2 = (rnd() * H) | 0; c2 = (rnd() * W) | 0; }
          else { r1 = vli; c1 = (rnd() * W) | 0; r2 = (rnd() * H) | 0; c2 = (rnd() * W) | 0; }
        } else { r1 = (rnd() * H) | 0; r2 = (rnd() * H) | 0; c1 = (rnd() * W) | 0; c2 = (rnd() * W) | 0; }
        if (r1 === r2 || c1 === c2) continue;
        const cells4 = [r1 * W + c1, r1 * W + c2, r2 * W + c1, r2 * W + c2];
        if (cells4.some(i => grid[i] !== 0)) continue;
        if (!(A[cells4[0]] === A[cells4[3]] && A[cells4[1]] === A[cells4[2]] && A[cells4[0]] !== A[cells4[1]])) continue;
        const affected = new Set([r1, r2, H + c1, H + c2]);
        const oldC = new Map();
        for (const a of affected) oldC.set(a, costs[a]);
        for (const i of cells4) A[i] = A[i] === 1 ? 2 : 1;
        let dE = 0;
        const newC = new Map();
        for (const a of affected) { const c = lineCostOf(P, A, grid, a); newC.set(a, c); dE += c - oldC.get(a); }
        if (dE < 0 || (dE === 0 && rnd() < 0.7) || rnd() < 0.04) {
          for (const [a, c] of newC) costs[a] = c;
          E += dE;
          for (const i of cells4) lastFlip[i] = iter;
        } else for (const i of cells4) A[i] = A[i] === 1 ? 2 : 1;
        done = true;
      }
      if (E < bestE) { bestE = E; bestA = A.slice(); sinceImprove = 0; }
      if (done) continue;
    }
    if (rnd() < 0.5) {
      // line-repair move: set line to its min-flip completion
      const rep = lineRepair(P, A, grid, li);
      const LL = li < H ? W : H;
      const flips = [];
      for (let p = 0; p < LL; p++) { const gi = P.cellIndex(li, p); if (A[gi] !== rep[p] && grid[gi] === 0) flips.push(gi); }
      if (flips.length) {
        const affected = new Set([li]);
        for (const gi of flips) affected.add(li < H ? H + (gi % W) : (gi / W) | 0);
        const oldCosts = new Map();
        for (const a of affected) oldCosts.set(a, costs[a]);
        for (const gi of flips) A[gi] = A[gi] === 1 ? 2 : 1;
        let dE = 0;
        const newCosts = new Map();
        for (const a of affected) { const c = lineCostOf(P, A, grid, a); newCosts.set(a, c); dE += c - oldCosts.get(a); }
        const accept = dE <= 0 ? (dE < 0 || rnd() < 0.6) : rnd() < Math.exp(-dE / temp());
        if (accept) { for (const [a, c] of newCosts) costs[a] = c; E += dE; for (const gi of flips) lastFlip[gi] = iter; }
        else for (const gi of flips) A[gi] = A[gi] === 1 ? 2 : 1;
      }
      if (E < bestE) { bestE = E; bestA = A.slice(); sinceImprove = 0; }
      if (sinceImprove > 2500) {
        restarts++;
        if (restarts % 3 === 0) { initA(0.04); }
        else if (restarts % 3 === 1) { A.set(bestA); perturbViolated(8 + ((rnd() * 8) | 0)); }
        else { A.set(bestA); for (let t = 0; t < 10; t++) { const gi = (rnd() * N) | 0; if (grid[gi] === 0) A[gi] = A[gi] === 1 ? 2 : 1; } }
        recomputeAll();
        if (E < bestE) { bestE = E; bestA = A.slice(); }
        sinceImprove = 0;
      }
      continue;
    }
    const L = P.extract(A, li);
    for (let p = 0; p < L; p++) P.locked[p] = grid[P.cellIndex(li, p)] !== 0 ? 1 : 0;
    P.minCost(P.lines[li], L);
    const cf = P.cf.slice(0, L), ce = P.ce.slice(0, L);
    // candidates by line delta
    const cand = [];
    for (let p = 0; p < L; p++) {
      const gi = P.cellIndex(li, p);
      if (grid[gi] !== 0) continue;
      const delta = (A[gi] === 1 ? ce[p] : cf[p]) - costs[li];
      cand.push([delta, gi]);
    }
    if (cand.length === 0) continue;
    cand.sort((a, b) => a[0] - b[0]);
    // evaluate top candidates exactly
    let bestDelta = Infinity, bestCell = -1, bestNewLi = 0, bestNewPerp = 0, bestPerp = -1;
    const topK = Math.min(cand.length, E <= 24 ? 7 : 4);
    for (let t = 0; t < topK; t++) {
      const gi = cand[t][1];
      if (P.work > budget) break;
      const perp = li < H ? H + (gi % W) : (gi / W) | 0;
      A[gi] = A[gi] === 1 ? 2 : 1;
      const nLi = lineCostOf(P, A, grid, li);
      const nPerp = lineCostOf(P, A, grid, perp);
      A[gi] = A[gi] === 1 ? 2 : 1;
      let delta = (nLi - costs[li]) + (nPerp - costs[perp]);
      if (iter - lastFlip[gi] <= 7 && delta >= 0) delta += 100;
      if (delta < bestDelta) { bestDelta = delta; bestCell = gi; bestNewLi = nLi; bestNewPerp = nPerp; bestPerp = perp; }
    }
    let doFlip = false;
    if (bestDelta <= 0 || rnd() < Math.exp(-bestDelta / temp())) doFlip = true;
    else if (rnd() < 0.25) { // random walk among candidates
      const gi = cand[(rnd() * Math.min(cand.length, 8)) | 0][1];
      const perp = li < H ? H + (gi % W) : (gi / W) | 0;
      A[gi] = A[gi] === 1 ? 2 : 1;
      const nLi = lineCostOf(P, A, grid, li);
      const nPerp = lineCostOf(P, A, grid, perp);
      E += (nLi - costs[li]) + (nPerp - costs[perp]);
      costs[li] = nLi; costs[perp] = nPerp;
      lastFlip[gi] = iter;
      doFlip = false;
    } else doFlip = true;
    if (doFlip && bestCell >= 0) {
      A[bestCell] = A[bestCell] === 1 ? 2 : 1;
      E += bestDelta >= 100 ? bestDelta - 100 : bestDelta;
      costs[li] = bestNewLi; costs[bestPerp] = bestNewPerp;
      lastFlip[bestCell] = iter;
    }
    if (E < bestE) { bestE = E; bestA = A.slice(); sinceImprove = 0; }
    if (sinceImprove > 2500) {
      restarts++;
      if (restarts % 3 === 0) { initA(0.04); }
      else if (restarts % 3 === 1) { A.set(bestA); perturbViolated(8 + ((rnd() * 10) | 0)); }
      else { A.set(bestA); for (let t = 0; t < 12; t++) { const gi = (rnd() * N) | 0; if (grid[gi] === 0) A[gi] = A[gi] === 1 ? 2 : 1; } }
      recomputeAll();
      if (E < bestE) { bestE = E; bestA = A.slice(); }
      sinceImprove = 0;
    }
  }
  if (bestE === 0 && P.verify(bestA)) return { grid: bestA, E: 0 };
  return { grid: bestA, E: bestE };
}

// Enumerate completions of line li within maxFlips flips of A (top-level).
function lineCompletionsTop(P, A, grid, li, maxFlips, cap) {
  const L = P.extract(A, li);
  for (let p = 0; p < L; p++) P.locked[p] = grid[P.cellIndex(li, p)] !== 0 ? 1 : 0;
  const line = P.lines[li];
  const baseCost = P.minCost(line, L);
  if (baseCost > maxFlips) return [];
  const { S, nextF, nextE } = line;
  const B = P.B, cells = P.cells, locked = P.locked;
  const INF = 1e9;
  const out = [];
  const flips = [];
  const walk = (p, s, used) => {
    if (out.length >= cap) return;
    if (p === L) { out.push(flips.map(pp => P.cellIndex(li, pp))); return; }
    const bn = (p + 1) * S;
    const cF = cells[p] === 1 ? 0 : (locked[p] ? INF : 1);
    const cE = cells[p] === 2 ? 0 : (locked[p] ? INF : 1);
    const opts = cells[p] === 1 ? [[1, cF, nextF[s]], [2, cE, nextE[s]]] : [[2, cE, nextE[s]], [1, cF, nextF[s]]];
    for (const [v, c, t] of opts) {
      if (t < 0 || c >= INF) continue;
      if (used + c + B[bn + t] > maxFlips) continue;
      const isFlip = v !== cells[p];
      if (isFlip) flips.push(p);
      walk(p + 1, t, used + c);
      if (isFlip) flips.pop();
      if (out.length >= cap) return;
    }
  };
  walk(0, 0, 0);
  return out;
}

// Local search with line-completion moves and an exact line-cost cache.
function lsComplete(P, grid, beliefs, budget, seed) {
  const { W, H, N } = P;
  rngState = seed;
  const startWork = P.work;
  const temp = () => 0.05 + 1.1 * Math.max(0, 1 - (P.work - startWork) / Math.max(1, budget - startWork));
  let ls = 987654321;
  const lcg = () => { ls = (ls * 1103515245 + 12345) & 0x7fffffff; return ls; };
  const z1 = new Uint32Array(N), z2 = new Uint32Array(N);
  for (let i = 0; i < N; i++) { z1[i] = (lcg() * 65536 + lcg()) >>> 0; z2[i] = (lcg() * 65536 + lcg()) >>> 0; }
  const A = new Int8Array(N);
  for (let i = 0; i < N; i++) A[i] = grid[i] !== 0 ? grid[i] : (beliefs[i] >= 0 ? 1 : 2);
  const lineHash = new Uint32Array(P.nLines);
  const initHash = () => { for (let li = 0; li < P.nLines; li++) { const L = li < H ? W : H; let hh = 0; for (let p = 0; p < L; p++) { const gi = P.cellIndex(li, p); hh ^= (A[gi] === 1 ? z1[gi] : z2[gi]); } lineHash[li] = hh >>> 0; } };
  initHash();
  const costCache = new Map();
  const costOf = (li) => { const key = li + ':' + lineHash[li]; let c = costCache.get(key); if (c === undefined) { c = lineCostOf(P, A, grid, li); costCache.set(key, c); } return c; };
  const flip = (i) => { A[i] = A[i] === 1 ? 2 : 1; lineHash[(i / W) | 0] ^= (z1[i] ^ z2[i]); lineHash[H + (i % W)] ^= (z1[i] ^ z2[i]); };
  const costs = new Float64Array(P.nLines);
  let E = 0;
  const recompute = () => { E = 0; for (let li = 0; li < P.nLines; li++) { costs[li] = costOf(li); E += costs[li]; } };
  recompute();
  let bestA = A.slice(), bestE = E;
  const evalFlips = (flips) => {
    const affected = new Set();
    for (const i of flips) { affected.add((i / W) | 0); affected.add(H + (i % W)); }
    for (const i of flips) flip(i);
    let nE = E; const nc = new Map();
    for (const li of affected) { const c = costOf(li); nc.set(li, c); nE += c - costs[li]; }
    for (const i of flips) flip(i);
    return [nE, nc];
  };
  const applyFlips = (flips, nE, nc) => { for (const i of flips) flip(i); for (const [li, c] of nc) costs[li] = c; E = nE; };
  let since = 0, restarts = 0;
  const violated = [];
  while (P.work < budget) {
    if (E === 0) { if (P.verify(A)) return { grid: A.slice(), E: 0 }; }
    since++;
    violated.length = 0;
    let tot = 0;
    for (let li = 0; li < P.nLines; li++) if (costs[li] > 0) { violated.push(li); tot += costs[li]; }
    if (!violated.length) break;
    let pick = rnd() * tot, li = violated[0];
    for (const v of violated) { pick -= costs[v]; if (pick <= 0) { li = v; break; } }
    const r = rnd();
    if (r < 0.5) {
      const comps = lineCompletionsTop(P, A, grid, li, costs[li] + 2, 16);
      if (comps.length) {
        const scored = comps.map(c => [evalFlips(c)[0], c]).sort((a, b) => a[0] - b[0]);
        const idx = rnd() < 0.6 ? 0 : (rnd() * Math.min(5, scored.length)) | 0;
        const [nE, comp] = scored[idx];
        const dE = nE - E;
        if (dE <= 0 || rnd() < Math.exp(-dE / temp())) { const [, nc] = evalFlips(comp); applyFlips(comp, nE, nc); }
      }
    } else if (r < 0.75) {
      const rep = lineRepair(P, A, grid, li);
      const LL = li < H ? W : H;
      const flips = [];
      for (let p = 0; p < LL; p++) { const gi = P.cellIndex(li, p); if (A[gi] !== rep[p] && grid[gi] === 0) flips.push(gi); }
      if (flips.length) {
        const [nE, nc] = evalFlips(flips);
        const dE = nE - E;
        if (dE <= 0 ? (dE < 0 || rnd() < 0.6) : rnd() < Math.exp(-dE / temp())) applyFlips(flips, nE, nc);
      }
    } else {
      const L = P.extract(A, li);
      for (let p = 0; p < L; p++) P.locked[p] = grid[P.cellIndex(li, p)] !== 0 ? 1 : 0;
      P.minCost(P.lines[li], L);
      const cand = [];
      for (let p = 0; p < L; p++) { const gi = P.cellIndex(li, p); if (grid[gi] !== 0) continue; cand.push([(A[gi] === 1 ? P.ce[p] : P.cf[p]) - costs[li], gi]); }
      cand.sort((a, b) => a[0] - b[0]);
      let bD = Infinity, bI = -1, bNc = null, bNE = 0;
      for (const [, gi] of cand.slice(0, 5)) {
        const [nE, nc] = evalFlips([gi]);
        if (nE - E < bD) { bD = nE - E; bI = gi; bNc = nc; bNE = nE; }
      }
      if (bI >= 0 && (bD <= 0 || rnd() < Math.exp(-bD / temp()))) applyFlips([bI], bNE, bNc);
    }
    if (E < bestE) { bestE = E; bestA = A.slice(); since = 0; }
    if (since > 3000) {
      restarts++; since = 0;
      A.set(bestA); initHash();
      for (let t = 0; t < 5; t++) {
        const v = [];
        for (let l2 = 0; l2 < P.nLines; l2++) if (costs[l2] > 0) v.push(l2);
        if (!v.length) break;
        const l2 = v[(rnd() * v.length) | 0];
        const comps = lineCompletionsTop(P, A, grid, l2, costs[l2] + 2, 12);
        if (comps.length) { const c = comps[(rnd() * comps.length) | 0]; for (const i of c) flip(i); }
      }
      recompute();
      if (E < bestE) { bestE = E; bestA = A.slice(); }
    }
  }
  if (bestE === 0 && P.verify(bestA)) return { grid: bestA, E: 0 };
  return { grid: bestA, E: bestE };
}

// ---------- components ----------
function smallestComponent(P, grid) {
  const { W, H } = P;
  const seenR = new Uint8Array(H), seenC = new Uint8Array(W);
  let best = null;
  for (let y0 = 0; y0 < H; y0++) {
    if (seenR[y0]) continue;
    let has = false;
    for (let x = 0; x < W; x++) if (grid[y0 * W + x] === 0) { has = true; break; }
    if (!has) { seenR[y0] = 1; continue; }
    const cells = [], lines = [];
    const stack = [y0]; seenR[y0] = 1;
    while (stack.length) {
      const y = stack.pop(); lines.push(y);
      for (let x = 0; x < W; x++) {
        if (grid[y * W + x] !== 0) continue;
        cells.push(y * W + x);
        if (!seenC[x]) {
          seenC[x] = 1; lines.push(H + x);
          for (let yy = 0; yy < H; yy++) if (grid[yy * W + x] === 0 && !seenR[yy]) { seenR[yy] = 1; stack.push(yy); }
        }
      }
    }
    if (!best || cells.length < best.cells.length) best = { cells, lines };
  }
  return best;
}

let rngState = 123456789;
function rnd() {
  rngState ^= rngState << 13; rngState ^= rngState >>> 17; rngState ^= rngState << 5;
  return (rngState >>> 0) / 4294967296;
}

// ---------- iterative DFS ----------
function dfs(P, grid0, budget, ctx) {
  const makeChildren = (g) => {
    const comp = smallestComponent(P, g);
    if (!comp) return null;
    if (ctx.focus && ctx.guide) {
      // focus mode: block-branch on a focus line when a block has few starts,
      // else branch on a focus cell (guide value first)
      let fLine = -1, fLog = Infinity;
      for (const li of comp.lines) {
        const L = li < P.H ? P.W : P.H;
        let hasF = false;
        for (let p = 0; p < L; p++) { const gi = P.cellIndex(li, p); if (g[gi] === 0 && ctx.focus[gi]) { hasF = true; break; } }
        if (hasF && P.lineLog[li] < fLog) { fLog = P.lineLog[li]; fLine = li; }
      }
      if (fLine >= 0) {
        const line = P.lines[fLine];
        const L = P.extract(g, fLine);
        const r = P.solveDP(line, L);
        if (r.ok) {
          const starts = P.blockStarts(line, L);
          let bj = -1, bs = null;
          for (let j = 0; j < line.k; j++) if (starts[j].length >= 2 && (bs === null || starts[j].length < bs.length)) { bj = j; bs = starts[j]; }
          if (bj >= 0 && bs.length <= 12) {
            const scored = bs.map(s => {
              let sc = 0;
              for (let p = s; p < s + line.b[bj]; p++) sc += ctx.guide[P.cellIndex(fLine, p)] === 1 ? 1 : -1;
              if (s > 0) sc += ctx.guide[P.cellIndex(fLine, s - 1)] === 2 ? 1 : -1;
              if (s + line.b[bj] < L) sc += ctx.guide[P.cellIndex(fLine, s + line.b[bj])] === 2 ? 1 : -1;
              if (ctx.restart > 0) sc += rnd() * ctx.restart * 2;
              return [sc, s];
            }).sort((a, b) => b[0] - a[0] || a[1] - b[1]);
            return scored.map(([, s]) => ({ kind: 'block', line: fLine, bj, s, L }));
          }
        }
      }
      let cell = -1, bestScore = -Infinity;
      for (const c of comp.cells) {
        if (!ctx.focus[c]) continue;
        const im = ctx.impacts[c] >= 0 ? ctx.impacts[c] : 0;
        const sc = im * 2 - (P.lineLog[(c / P.W) | 0] + P.lineLog[P.H + (c % P.W)]) * 0.01 + (ctx.restart > 0 ? rnd() * ctx.restart * 3 : 0);
        if (sc > bestScore) { bestScore = sc; cell = c; }
      }
      if (cell >= 0) {
        const gv = ctx.guide[cell];
        return [{ kind: 'cell', cell, v: gv }, { kind: 'cell', cell, v: gv === 1 ? 2 : 1 }];
      }
    }
    let candLines = comp.lines;
    if (ctx.focus) {
      const fl = [];
      for (const li of comp.lines) {
        const L = li < P.H ? P.W : P.H;
        for (let p = 0; p < L; p++) { const gi = P.cellIndex(li, p); if (g[gi] === 0 && ctx.focus[gi]) { fl.push(li); break; } }
      }
      if (fl.length) candLines = fl;
    }
    let bestLine = -1, bestLog = Infinity;
    for (const li of candLines) if (P.lineLog[li] < bestLog) { bestLog = P.lineLog[li]; bestLine = li; }
    const line = P.lines[bestLine];
    const L = P.extract(g, bestLine);
    const r = P.solveDP(line, L);
    if (!r.ok) return [];
    const starts = P.blockStarts(line, L);
    let bj = -1, bs = null;
    for (let j = 0; j < line.k; j++) {
      if (starts[j].length >= 2 && (bs === null || starts[j].length < bs.length)) { bj = j; bs = starts[j]; }
    }
    const margCopy = P.marg.slice(0, L);
    if (bj !== -1 && bs.length <= 24) {
      const scored = bs.map(s => {
        let sc = 0;
        for (let p = s; p < s + line.b[bj]; p++) sc += margCopy[p];
        if (s > 0) sc += 1 - margCopy[s - 1];
        if (s + line.b[bj] < L) sc += 1 - margCopy[s + line.b[bj]];
        if (ctx.beliefs) {
          let bs2 = 0;
          for (let p = s; p < s + line.b[bj]; p++) bs2 += ctx.beliefs[P.cellIndex(bestLine, p)];
          if (s > 0) bs2 -= ctx.beliefs[P.cellIndex(bestLine, s - 1)];
          if (s + line.b[bj] < L) bs2 -= ctx.beliefs[P.cellIndex(bestLine, s + line.b[bj])];
          sc += bs2 * 0.15;
        }
        if (ctx.guide) {
          let gs = 0;
          for (let p = s; p < s + line.b[bj]; p++) gs += ctx.guide[P.cellIndex(bestLine, p)] === 1 ? 1 : -1;
          if (s > 0) gs += ctx.guide[P.cellIndex(bestLine, s - 1)] === 2 ? 1 : -1;
          if (s + line.b[bj] < L) gs += ctx.guide[P.cellIndex(bestLine, s + line.b[bj])] === 2 ? 1 : -1;
          sc += gs * (ctx.guideWeight ?? 0.4);
        }
        if (ctx.restart > 0) sc += rnd() * ctx.restart * 0.6;
        return [sc, s];
      }).sort((a, b) => b[0] - a[0] || a[1] - b[1]);
      return scored.map(([, s]) => ({ kind: 'block', line: bestLine, bj, s, L }));
    }
    let cell = comp.cells[0], bestScore = -Infinity;
    for (const c of comp.cells) {
      const im = ctx.impacts[c] >= 0 ? ctx.impacts[c] : 0;
      const m = (P.rowMarg[c] + P.colMarg[c]) / 2;
      const sc = im * 2 + (1 - Math.abs(m - 0.5) * 2) + (ctx.focus && ctx.focus[c] ? 1000 : 0) + (ctx.restart > 0 ? rnd() * ctx.restart : 0);
      if (sc > bestScore) { bestScore = sc; cell = c; }
    }
    let m = ctx.beliefs ? sigmoid(ctx.beliefs[cell]) : (P.rowMarg[cell] + P.colMarg[cell]) / 2;
    if (ctx.guide) m = ctx.guide[cell] === 1 ? 0.75 : 0.25;
    const order = m >= 0.5 ? [1, 2] : [2, 1];
    return order.map(v => ({ kind: 'cell', cell, v }));
  };
  const applyChild = (g, ch) => {
    const gg = g.slice();
    const seeds = [];
    let changed = 0;
    if (ch.kind === 'cell') {
      if (gg[ch.cell] !== 0) return null;
      gg[ch.cell] = ch.v; changed++;
      seeds.push((ch.cell / P.W) | 0, P.H + (ch.cell % P.W));
    } else {
      const line = P.lines[ch.line], b = line.b[ch.bj];
      seeds.push(ch.line);
      const set = (p, v) => { const gi = P.cellIndex(ch.line, p); if (gg[gi] === 0) { gg[gi] = v; changed++; seeds.push(ch.line < P.H ? P.H + (gi % P.W) : (gi / P.W) | 0); } else if (gg[gi] !== v) changed = -1e9; };
      for (let p = ch.s; p < ch.s + b; p++) set(p, 1);
      if (ch.s > 0) set(ch.s - 1, 2);
      if (ch.s + b < ch.L) set(ch.s + b, 2);
      if (changed <= 0) return null;
    }
    const r = P.propagate(gg, seeds, budget);
    return r === 1 ? gg : r === -1 ? 'cut' : null;
  };
  const enterNode = (g, depth) => {
    let u = P.unknowns(g);
    if (u < ctx.bestU) { ctx.bestU = u; ctx.best = g.slice(); }
    if (u === 0) return { solved: P.verify(g) ? g : null, dead: !P.verify(g) };
    if (u <= 700 || (depth <= 2 && u <= 1500) || (ctx.focus && u <= 1200)) {
      const cap = ctx.cheapProbe ? 220_000 : u <= 300 ? 3_000_000 : ctx.focus ? 1_600_000 : 900_000;
      const slice = Math.min(budget, P.work + Math.min(cap, Math.max(60000, (budget - P.work) * 0.05)));
      const pr = probe(P, g, slice, ctx.impacts, ctx.cheapProbe ? 40 : u <= 300 ? 100000 : 120, ctx.cheapProbe ? 16 : u <= 300 ? 90 : 32, ctx.focus);
      if (pr === 0) return { dead: true };
      u = P.unknowns(g);
      if (u < ctx.bestU) { ctx.bestU = u; ctx.best = g.slice(); }
      if (u === 0) return { solved: P.verify(g) ? g : null, dead: !P.verify(g) };
    } else if (depth > 0) {
      // cheap mini-probe for dead-branch pruning
      const slice = Math.min(budget, P.work + 350_000);
      const pr = probe(P, g, slice, ctx.impacts, 30, 16, ctx.focus);
      if (pr === 0) return { dead: true };
      u = P.unknowns(g);
      if (u < ctx.bestU) { ctx.bestU = u; ctx.best = g.slice(); }
      if (u === 0) return { solved: P.verify(g) ? g : null, dead: !P.verify(g) };
    }
    const children = makeChildren(g);
    if (children === null) return { solved: g };
    if (children.length === 0) return { dead: true };
    return { children };
  };
  // dead-state memo: grids proven to have no solution extension
  if (!ctx.deadSet) {
    ctx.deadSet = new Set();
    let s = 1234567;
    const lcg = () => { s = (s * 1103515245 + 12345) & 0x7fffffff; return s; };
    ctx.z1 = new Uint32Array(P.N); ctx.z2 = new Uint32Array(P.N);
    for (let i = 0; i < P.N; i++) { ctx.z1[i] = (lcg() * 65536 + lcg()) >>> 0; ctx.z2[i] = (lcg() * 65536 + lcg()) >>> 0; }
  }
  const hashGrid = (g) => { let a = 0, b = 0; for (let i = 0; i < P.N; i++) { if (g[i] === 1) a ^= ctx.z1[i]; else if (g[i] === 2) b ^= ctx.z2[i]; } return a + ':' + b; };
  const root = grid0.slice();
  if (ctx.deadSet.has(hashGrid(root))) { ctx.provenUnsat = true; return null; }
  const r0 = enterNode(root, 0);
  if (r0.solved) return r0.solved;
  if (r0.dead) { ctx.deadSet.add(hashGrid(root)); ctx.provenUnsat = true; return null; }
  const stack = [{ grid: root, children: r0.children, idx: 0, depth: 0, cut: false }];
  while (stack.length) {
    if (P.work > budget) return null;
    const fr = stack[stack.length - 1];
    if (fr.idx >= fr.children.length) { if (!fr.cut) ctx.deadSet.add(hashGrid(fr.grid)); stack.pop(); continue; }
    const ch = fr.children[fr.idx++];
    ctx.nodes++;
    const gg = applyChild(fr.grid, ch);
    if (gg === 'cut') { fr.cut = true; continue; }
    if (!gg) continue;
    if (ctx.deadSet.has(hashGrid(gg))) continue;
    const ent = enterNode(gg, fr.depth + 1);
    if (ent.solved) return ent.solved;
    if (ent.dead) { ctx.deadSet.add(hashGrid(gg)); continue; }
    stack.push({ grid: gg, children: ent.children, idx: 0, depth: fr.depth + 1, cut: false });
  }
  ctx.provenUnsat = true;
  return null;
}

// BP-guided decimation: fix confident cells in batches, refresh BP (warm
// start) after each accepted batch, bisect batches on contradiction.
function bpDecimate(P, grid, budget, ctx) {
  const { W, H, N } = P;
  const impacts = ctx.impacts;
  const check = (g) => {
    const u = P.unknowns(g);
    if (u >= 1200) return 1;
    const slice = Math.min(budget, P.work + (u < 300 ? 2_200_000 : 1_100_000));
    return probe(P, g, slice, impacts, u < 300 ? 100000 : 60, 30);
  };
  const solve = (cur, msgs, depth) => {
    if (P.work > budget) return null;
    const u = P.unknowns(cur);
    if (u === 0) return P.verify(cur) ? cur : null;
    if (u <= 900) {
      const pr = probe(P, cur, Math.min(budget, P.work + 18_000_000), impacts, 100000, 90);
      if (pr === 0) return null;
      if (P.unknowns(cur) === 0) return P.verify(cur) ? cur : null;
      ctx.beliefs = beliefProp(P, cur, Math.min(budget, P.work + 8_000_000), 80, 0, 30, msgs);
      return dfs(P, cur, budget, ctx);
    }
    const bpSlice = Math.min(budget, P.work + Math.max(8_000_000, (budget - P.work) * (depth === 0 ? 0.2 : 0.07)));
    const beliefs = beliefProp(P, cur, bpSlice, depth === 0 ? 160 : 45, 0, 30, msgs);
    const order = [];
    for (let i = 0; i < N; i++) if (cur[i] === 0) order.push(i);
    order.sort((a, b) => Math.abs(beliefs[b]) - Math.abs(beliefs[a]) || a - b);
    // adaptive batch: confident head of the order, sized by belief gap
    let batchSize = 24;
    const topAbs = order.length ? Math.abs(beliefs[order[0]]) : 0;
    while (batchSize < Math.min(110, order.length) && Math.abs(beliefs[order[batchSize]]) >= Math.max(3, topAbs * 0.55)) batchSize += 8;
    return tryBatch(cur, order.slice(0, batchSize), beliefs, depth);
  };
  const tryBatch = (cur, batch, beliefs, depth) => {
    if (P.work > budget) return null;
    const g = cur.slice();
    const seeds = new Set();
    for (const i of batch) if (g[i] === 0) { g[i] = beliefs[i] >= 0 ? 1 : 2; seeds.add((i / W) | 0); seeds.add(H + (i % W)); }
    const pr = P.propagate(g, [...seeds], budget);
    if (pr === 1) {
      const cr = check(g);
      if (cr === 1 || cr === -1) {
        const r = solve(g, beliefs.msgs, depth + 1);
        if (r) return r;
        if (P.work > budget) return null;
      }
    }
    if (pr === -1) return null;
    if (batch.length === 1) {
      const i = batch[0];
      if (cur[i] !== 0) return solve(cur, beliefs.msgs, depth + 1);
      const g2 = cur.slice();
      g2[i] = beliefs[i] >= 0 ? 2 : 1;
      if (P.propagate(g2, [(i / W) | 0, H + (i % W)], budget) !== 1) return null;
      if (check(g2) === 0) return null;
      return solve(g2, beliefs.msgs, depth + 1);
    }
    const mid = batch.length >> 1;
    return tryBatch(cur, batch.slice(0, mid), beliefs, depth);
  };
  return solve(grid.slice(), null, 0);
}

function solvePuzzle(p, budget, variant = 0) {
  const P = new Puzzle(p);
  const grid = new Int8Array(P.N);
  let r = P.propagate(grid, null, budget);
  if (r !== 1) return { grid, solved: false, work: P.work, P, bestU: P.N, nodes: 0 };
  const impacts = new Float64Array(P.N).fill(-1);
  const area = P.N;
  let big = area > 2600;
  const uStart = P.unknowns(grid);
  const probeBudget = Math.min(budget, P.work + (big ? 20_000_000 : Math.max(5_000_000, Math.min(60_000_000, area * 35000, budget * 0.38))));
  r = probe(P, grid, probeBudget, impacts, big ? 240 : 100000, big ? 80 : 140);
  if (r === 0) return { grid, solved: false, work: P.work, P, bestU: P.N, nodes: 0 };
  let u = P.unknowns(grid);
  if (u > 0 && u < uStart * 0.97) {
    r = blockProbe(P, grid, Math.min(budget, P.work + (big ? 8_000_000 : Math.max(2_000_000, Math.min(25_000_000, budget * 0.1)))), 40, 90);
    if (r === 0) return { grid, solved: false, work: P.work, P, bestU: P.N, nodes: 0 };
    u = P.unknowns(grid);
    if (u > 0 && !big && P.work < probeBudget) {
      r = probe(P, grid, probeBudget, impacts, 100000, 90);
      if (r === 0) return { grid, solved: false, work: P.work, P, bestU: P.N, nodes: 0 };
      u = P.unknowns(grid);
      }
  }
  if (u === 0) return { grid, solved: P.verify(grid), work: P.work, P, bestU: 0, nodes: 0 };
  if (u > 700) big = true; // probing stalled: use the BP pipeline
  const ctx = { best: grid.slice(), bestU: u, nodes: 0, impacts, restart: 0, beliefs: null };
  if (!big) {
    let sol = dfs(P, grid, budget, ctx);
    let attempt = 0;
    while (!sol && P.work < budget && attempt < 4) {
      attempt++;
      ctx.restart = attempt;
      rngState = 987654321 + attempt * 7919 + variant * 104729;
      sol = dfs(P, grid, budget, ctx);
    }
    if (sol) return { grid: sol, solved: true, work: P.work, P, bestU: 0, nodes: ctx.nodes };
    return { grid: ctx.best, solved: false, work: P.work, P, bestU: ctx.bestU, nodes: ctx.nodes };
  }
  // ---- big tier ----
  const roundedE = (bel) => {
    const A = new Int8Array(P.N);
    for (let i = 0; i < P.N; i++) A[i] = grid[i] !== 0 ? grid[i] : (bel[i] >= 0 ? 1 : 2);
    let E = 0;
    for (let li = 0; li < P.nLines; li++) E += lineCostOf(P, A, grid, li);
    return { A, E };
  };
  let beliefs = beliefProp(P, grid, Math.min(budget, P.work + (budget - P.work) * 0.28), 260);
  let plainEval = roundedE(beliefs);
  // if BP looks unconverged (high rounded energy), extend it warm-started
  if (plainEval.E > 24 && beliefs.truncated && area > 1400 && budget - P.work > 70_000_000) {
    const b2 = beliefProp(P, grid, Math.min(budget, P.work + Math.min(95_000_000, (budget - P.work) * 0.3)), 260, 0, 30, beliefs.msgs);
    const e2 = roundedE(b2);
    if (e2.E < plainEval.E) { beliefs = b2; plainEval = e2; }
  }
  ctx.beliefs = beliefs;
  if (P.verify(plainEval.A)) return { grid: plainEval.A, solved: true, work: P.work, P, bestU: 0, nodes: 0, E: 0 };
  // BP fixing attempt: fix confident cells, propagate, DFS the rest
  const bpFix = (bel, thresh, frac) => {
    const g2 = grid.slice();
    const seeds = new Set();
    for (let i = 0; i < P.N; i++) if (g2[i] === 0 && Math.abs(bel[i]) >= thresh) {
      g2[i] = bel[i] >= 0 ? 1 : 2;
      seeds.add((i / P.W) | 0); seeds.add(P.H + (i % P.W));
    }
    if (P.propagate(g2, [...seeds], budget) !== 1) return null;
    if (P.unknowns(g2) === 0) return P.verify(g2) ? g2 : null;
    ctx.beliefs = bel;
    return dfs(P, g2, Math.min(budget, P.work + (budget - P.work) * frac), ctx);
  };
  {
    const sol = bpFix(beliefs, 5.5, area > 2600 ? 0.14 : 0.24);
    if (sol) return { grid: sol, solved: true, work: P.work, P, bestU: 0, nodes: ctx.nodes, E: 0 };
  }
  // Reinforced BP under two schedules (warm-started from plain BP); keep the
  // beliefs that round to the lowest energy, keep all as consensus voters.
  const schedules = variant === 0 ? [[0.15, 15, 220], [0.3, 8, 150]] : variant === 1 ? [[0.3, 8, 150], [0.08, 25, 220]] : [[0.08, 25, 220], [0.15, 15, 220]];
  const bpVoters = [beliefs];
  let rBeliefs = beliefs, rE = plainEval.E;
  for (const [rf, rs, rr] of schedules) {
    const rb = beliefProp(P, grid, Math.min(budget, P.work + (budget - P.work) * 0.16), rr, rf, rs, beliefs.msgs);
    const re = roundedE(rb);
    if (P.verify(re.A)) return { grid: re.A, solved: true, work: P.work, P, bestU: 0, nodes: 0, E: 0 };
    bpVoters.push(rb);
    if (re.E < rE) { rE = re.E; rBeliefs = rb; }
  }
  const reinfBeliefs = bpVoters[1];
  const altBeliefs = bpVoters[2] ?? beliefs;
  ctx.beliefs = rBeliefs;
  {
    const sol = bpFix(rBeliefs, 5.0, 0.14);
    if (sol) return { grid: sol, solved: true, work: P.work, P, bestU: 0, nodes: ctx.nodes, E: 0 };
  }
  const focusDFS = (baseGrid, A, sliceBudget) => {
    const costs = new Float64Array(P.nLines);
    for (let li = 0; li < P.nLines; li++) costs[li] = lineCostOf(P, A, grid, li);
    const focus = new Uint8Array(P.N);
    for (let i = 0; i < P.N; i++) {
      if (grid[i] !== 0) continue;
      const y = (i / P.W) | 0, x = i % P.W;
      if (costs[y] > 0 || costs[P.H + x] > 0 || Math.abs(rBeliefs[i]) < 2.5 || (A[i] === 1) !== (rBeliefs[i] >= 0)) focus[i] = 1;
    }
    ctx.guide = A; ctx.focus = focus; ctx.guideWeight = 1.2;
    const sol = dfs(P, baseGrid, sliceBudget, ctx);
    ctx.guide = null; ctx.focus = null; ctx.guideWeight = 0.4;
    return sol;
  };
  const pairFlip = (A, sliceBudget) => {
    const costs = new Float64Array(P.nLines);
    const linesOf = (i) => [(i / P.W) | 0, P.H + (i % P.W)];
    let bestA = A.slice(), bestE = Infinity;
    const evalFlipSet = (flips, E) => {
      const affected = new Set();
      for (const i of flips) for (const li of linesOf(i)) affected.add(li);
      for (const i of flips) A[i] = A[i] === 1 ? 2 : 1;
      let nE = E;
      for (const li of affected) nE += lineCostOf(P, A, grid, li) - costs[li];
      for (const i of flips) A[i] = A[i] === 1 ? 2 : 1;
      return nE;
    };
    for (let step = 0; step < 80; step++) {
      let E = 0;
      for (let li = 0; li < P.nLines; li++) { costs[li] = lineCostOf(P, A, grid, li); E += costs[li]; }
      if (E === 0) return P.verify(A) ? A.slice() : null;
      if (E < bestE) { bestE = E; bestA = A.slice(); }
      const cellsSet = new Set();
      for (let li = 0; li < P.nLines; li++) if (costs[li] > 0) {
        const L = li < P.H ? P.W : P.H;
        for (let p = 0; p < L; p++) { const gi = P.cellIndex(li, p); if (grid[gi] === 0) cellsSet.add(gi); }
      }
      const cells = [...cellsSet];
      // exact single-flip deltas first (cheap), then pairs among the best singles
      const singles = [];
      for (const i of cells) {
        if (P.work > sliceBudget) { A.set(bestA); return null; }
        singles.push([evalFlipSet([i], E), i]);
      }
      singles.sort((a, b) => a[0] - b[0] || a[1] - b[1]);
      if (singles.length && singles[0][0] < E) { const i = singles[0][1]; A[i] = A[i] === 1 ? 2 : 1; continue; }
      // rectangle swaps anchored at violated lines: flip (r1,c1),(r1,c2),
      // (r2,c1),(r2,c2) with the alternating pattern; exact-evaluated
      {
        let rE = Infinity, rIdx = null;
        const rectNeutrals = [];
        const tryRect = (r1, r2, c1, c2) => {
          const cells4 = [r1 * P.W + c1, r1 * P.W + c2, r2 * P.W + c1, r2 * P.W + c2];
          if (cells4.some(i => grid[i] !== 0)) return;
          if (!(A[cells4[0]] === A[cells4[3]] && A[cells4[1]] === A[cells4[2]] && A[cells4[0]] !== A[cells4[1]])) return;
          const nE = evalFlipSet(cells4, E);
          if (nE < rE) { rE = nE; rIdx = cells4; }
          if (nE === E && rectNeutrals.length < 32) rectNeutrals.push(cells4);
        };
        outer:
        for (let li = 0; li < P.nLines; li++) {
          if (costs[li] === 0) continue;
          if (P.work > sliceBudget) break;
          // promising anchor positions: flipping there does not raise this
          // line's cost by more than 1
          const L = P.extract(A, li);
          for (let p = 0; p < L; p++) P.locked[p] = grid[P.cellIndex(li, p)] !== 0 ? 1 : 0;
          P.minCost(P.lines[li], L);
          const anchors = [];
          for (let p = 0; p < L; p++) {
            const gi = P.cellIndex(li, p);
            if (grid[gi] !== 0) continue;
            const fc = A[gi] === 1 ? P.ce[p] : P.cf[p];
            if (fc <= costs[li] + 1) anchors.push(p);
          }
          if (li >= P.H) { // violated column c1
            const c1 = li - P.H;
            for (const r1 of anchors) {
              for (let r2 = 0; r2 < P.H; r2++) {
                if (r2 === r1 || A[r2 * P.W + c1] === A[r1 * P.W + c1]) continue;
                for (let c2 = 0; c2 < P.W; c2++) {
                  if (c2 === c1) continue;
                  if (A[r1 * P.W + c2] !== A[r2 * P.W + c1] || A[r2 * P.W + c2] !== A[r1 * P.W + c1]) continue;
                  tryRect(r1, r2, c1, c2);
                  if (rE < E || P.work > sliceBudget) break outer;
                }
              }
            }
          } else { // violated row r1
            const r1 = li;
            for (const c1 of anchors) {
              for (let c2 = 0; c2 < P.W; c2++) {
                if (c2 === c1 || A[r1 * P.W + c2] === A[r1 * P.W + c1]) continue;
                for (let r2 = 0; r2 < P.H; r2++) {
                  if (r2 === r1) continue;
                  if (A[r2 * P.W + c1] !== A[r1 * P.W + c2] || A[r2 * P.W + c2] !== A[r1 * P.W + c1]) continue;
                  tryRect(r1, r2, c1, c2);
                  if (rE < E || P.work > sliceBudget) break outer;
                }
              }
            }
          }
        }
        if (P.work > sliceBudget) { A.set(bestA); return null; }
        if (rIdx && rE < E) { for (const i of rIdx) A[i] = A[i] === 1 ? 2 : 1; continue; }
        if (rectNeutrals.length) { const cells4 = rectNeutrals[(rnd() * rectNeutrals.length) | 0]; for (const i of cells4) A[i] = A[i] === 1 ? 2 : 1; continue; }
      }
      const top = singles.slice(0, 28).map(s => s[1]);
      let bE = Infinity, bI = -1, bJ = -1;
      const neutrals = [];
      for (let a = 0; a < top.length; a++) {
        for (let b = a + 1; b < top.length; b++) {
          if (P.work > sliceBudget) { A.set(bestA); return null; }
          const nE = evalFlipSet([top[a], top[b]], E);
          if (nE < bE) { bE = nE; bI = top[a]; bJ = top[b]; }
          if (nE === E && neutrals.length < 64) neutrals.push([top[a], top[b]]);
        }
      }
      // triples among the very best singles when pairs stall
      if (bE >= E && top.length >= 3 && E <= 8) {
        const t3 = top.slice(0, 16);
        let tE = Infinity, tIdx = null;
        for (let a = 0; a < t3.length; a++) for (let b = a + 1; b < t3.length; b++) for (let c = b + 1; c < t3.length; c++) {
          if (P.work > sliceBudget) { A.set(bestA); return null; }
          const nE = evalFlipSet([t3[a], t3[b], t3[c]], E);
          if (nE < tE) { tE = nE; tIdx = [t3[a], t3[b], t3[c]]; }
        }
        if (tIdx && tE < E) { for (const i of tIdx) A[i] = A[i] === 1 ? 2 : 1; continue; }
      }
      if (bE < E) { A[bI] = A[bI] === 1 ? 2 : 1; A[bJ] = A[bJ] === 1 ? 2 : 1; continue; }
      if (neutrals.length) { const [i, j] = neutrals[(rnd() * neutrals.length) | 0]; A[i] = A[i] === 1 ? 2 : 1; A[j] = A[j] === 1 ? 2 : 1; continue; }
      break;
    }
    A.set(bestA);
    return null;
  };
  // Bounded flip search: iterative deepening on Hamming distance from A,
  // with a Zobrist transposition table (flip sets commute).
  const flipSearch = (A0, sliceBudget) => {
    const A = A0.slice();
    const costs = new Float64Array(P.nLines);
    let E = 0, mx = 0;
    for (let li = 0; li < P.nLines; li++) { costs[li] = lineCostOf(P, A, grid, li); E += costs[li]; if (costs[li] > mx) mx = costs[li]; }
    if (E === 0) return P.verify(A) ? A : null;
    const flipped = new Uint8Array(P.N);
    rngState = 2463534242;
    const z1 = new Uint32Array(P.N), z2 = new Uint32Array(P.N);
    for (let i = 0; i < P.N; i++) { z1[i] = (rnd() * 4294967296) >>> 0; z2[i] = (rnd() * 4294967296) >>> 0; }
    let h1 = 0, h2 = 0;
    const seen = new Map();
    const dfsF = (flipsUsed, dmax) => {
      if (P.work > sliceBudget) return null;
      if (E === 0) return P.verify(A) ? A.slice() : null;
      const rem = dmax - flipsUsed;
      if (rem <= 0 || mx > rem || E > 2 * rem) return null;
      const key = h1 + ':' + h2;
      const prev = seen.get(key);
      if (prev !== undefined && (prev % 1000) <= flipsUsed && ((prev / 1000) | 0) >= dmax) return null;
      seen.set(key, dmax * 1000 + flipsUsed);
      let bestLi = -1, bestOpts = null;
      for (let li = 0; li < P.nLines; li++) {
        if (costs[li] === 0) continue;
        const L = P.extract(A, li);
        for (let p = 0; p < L; p++) P.locked[p] = grid[P.cellIndex(li, p)] !== 0 ? 1 : 0;
        P.minCost(P.lines[li], L);
        const opts = [];
        for (let p = 0; p < L; p++) {
          const gi = P.cellIndex(li, p);
          if (grid[gi] !== 0 || flipped[gi]) continue;
          const cOther = A[gi] === 1 ? P.ce[p] : P.cf[p];
          opts.push([cOther, gi]);
        }
        opts.sort((a, b) => a[0] - b[0] || a[1] - b[1]);
        // keep every option that does not raise this line's cost, plus the
        // best few that raise it slightly (a solution flip can look locally
        // bad when the line's solution differs in several cells)
        const keep = opts.filter(o => o[0] <= costs[li]);
        const useOpts = keep.length >= 10 ? keep.slice(0, 20) : opts.slice(0, 12);
        if (useOpts.length === 0) return null;
        if (!bestOpts || useOpts.length < bestOpts.length) { bestOpts = useOpts; bestLi = li; if (useOpts.length <= 2) break; }
      }
      // order children by the line-local flip cost already computed (cOther);
      // exact deltas are computed once per child actually taken
      const scored = bestOpts;
      for (const [, gi] of scored) {
        const perp = bestLi < P.H ? P.H + (gi % P.W) : (gi / P.W) | 0;
        const oldLi = costs[bestLi], oldPerp = costs[perp], oldE = E, oldMx = mx;
        A[gi] = A[gi] === 1 ? 2 : 1; flipped[gi] = 1; h1 ^= z1[gi]; h2 ^= z2[gi];
        costs[bestLi] = lineCostOf(P, A, grid, bestLi);
        costs[perp] = lineCostOf(P, A, grid, perp);
        E = oldE + (costs[bestLi] - oldLi) + (costs[perp] - oldPerp);
        mx = 0; for (let li = 0; li < P.nLines; li++) if (costs[li] > mx) mx = costs[li];
        const r = dfsF(flipsUsed + 1, dmax);
        if (r) return r;
        A[gi] = A[gi] === 1 ? 2 : 1; flipped[gi] = 0; h1 ^= z1[gi]; h2 ^= z2[gi];
        costs[bestLi] = oldLi; costs[perp] = oldPerp; E = oldE; mx = oldMx;
        if (P.work > sliceBudget) return null;
      }
      return null;
    };
    const lb = Math.max(mx, Math.ceil(E / 2));
    for (let dmax = lb; dmax <= lb + 40; dmax += 1) {
      const r = dfsF(0, dmax);
      if (r) return r;
      if (P.work > sliceBudget) return null;
    }
    return null;
  };
  // Repair DFS: fix every cell outside the violated lines (and confident
  // cells) to A's value, then exact-search the free neighborhood. Widen the
  // neighborhood on failure. Strong closer when LS energy is small.
  const repairDFS = (A, sliceBudget) => {
    const costs = new Float64Array(P.nLines);
    // per-cell flip cost in its row / column (line cost if this cell flips)
    const rowFlip = new Float64Array(P.N), colFlip = new Float64Array(P.N);
    for (let li = 0; li < P.nLines; li++) {
      const L = P.extract(A, li);
      for (let p = 0; p < L; p++) P.locked[p] = grid[P.cellIndex(li, p)] !== 0 ? 1 : 0;
      costs[li] = P.minCost(P.lines[li], L);
      for (let p = 0; p < L; p++) {
        const gi = P.cellIndex(li, p);
        const fc = A[gi] === 1 ? P.ce[p] : P.cf[p];
        if (li < P.H) rowFlip[gi] = fc; else colFlip[gi] = fc;
      }
    }
    for (let widen = 0; widen < 3 && P.work < sliceBudget; widen++) {
      const belThresh = widen === 0 ? 1.5 : widen === 1 ? 3 : 5;
      const slack = widen; // flip-cost slack over the line's current cost
      const g = grid.slice();
      const seeds = new Set();
      const focus = new Uint8Array(P.N);
      for (let i = 0; i < P.N; i++) {
        if (grid[i] !== 0) continue;
        const y = (i / P.W) | 0, x = i % P.W;
        const inViolated = costs[y] > 0 || costs[P.H + x] > 0;
        const free = inViolated
          || rowFlip[i] <= costs[y] + slack || colFlip[i] <= costs[P.H + x] + slack
          || Math.abs(rBeliefs[i]) < belThresh || (A[i] === 1) !== (rBeliefs[i] >= 0) || (widen === 2 && Math.abs(rBeliefs[i]) < 8);
        if (free) { if (inViolated) focus[i] = 1; }
        else { g[i] = A[i]; seeds.add(y); seeds.add(P.H + x); }
      }
      const pr = P.propagate(g, [...seeds], sliceBudget);
      if (pr !== 1) continue;
      if (P.unknowns(g) === 0) { if (P.verify(g)) return g; continue; }
      // belief-guided (not guide=A: A is exactly wrong on the violated lines)
      ctx.focus = focus; ctx.provenUnsat = false; ctx.cheapProbe = true;
      const wSlice = Math.min(sliceBudget, P.work + (sliceBudget - P.work) * (widen === 2 ? 1 : 0.55));
      ctx.restart = 0;
      let sol = dfs(P, g, Math.min(wSlice, P.work + (wSlice - P.work) * 0.6), ctx);
      if (!sol && P.work < wSlice && !ctx.provenUnsat) {
        ctx.restart = 1; rngState = 555777 + widen * 131;
        sol = dfs(P, g, wSlice, ctx);
        ctx.restart = 0;
      }
      ctx.focus = null; ctx.cheapProbe = false;
      if (sol) return sol;
    }
    return null;
  };
  // Enumerate completions of line li within maxFlips flips of A (DP walk
  // pruned by min-flips-to-accept). Returns flip sets (cell indices).
  const lineCompletions = (A, li, maxFlips, cap) => {
    const L = P.extract(A, li);
    for (let p = 0; p < L; p++) P.locked[p] = grid[P.cellIndex(li, p)] !== 0 ? 1 : 0;
    const line = P.lines[li];
    const baseCost = P.minCost(line, L);
    if (baseCost > maxFlips) return [];
    const { S, nextF, nextE } = line;
    const B = P.B, cells = P.cells, locked = P.locked;
    const INF = 1e9;
    const out = [];
    const flips = [];
    const walk = (p, s, used) => {
      if (out.length >= cap) return;
      if (p === L) { out.push(flips.map(pp => P.cellIndex(li, pp))); return; }
      const bn = (p + 1) * S;
      const cF = cells[p] === 1 ? 0 : (locked[p] ? INF : 1);
      const cE = cells[p] === 2 ? 0 : (locked[p] ? INF : 1);
      const opts = cells[p] === 1 ? [[1, cF, nextF[s]], [2, cE, nextE[s]]] : [[2, cE, nextE[s]], [1, cF, nextF[s]]];
      for (const [v, c, t] of opts) {
        if (t < 0 || c >= INF) continue;
        if (used + c + B[bn + t] > maxFlips) continue;
        const isFlip = v !== cells[p];
        if (isFlip) flips.push(p);
        walk(p + 1, t, used + c);
        if (isFlip) flips.pop();
        if (out.length >= cap) return;
      }
    };
    walk(0, 0, 0);
    return out;
  };
  // Best-first completion search: branch on whole-line completions of a
  // violated line (each move fixes that line), heap ordered by (E, depth),
  // transposition on the flip set. Strong closer for low-energy LS results.
  const completionSearch = (A0, sliceBudget) => {
    const costs0 = new Float64Array(P.nLines);
    let E0 = 0;
    for (let li = 0; li < P.nLines; li++) { costs0[li] = lineCostOf(P, A0, grid, li); E0 += costs0[li]; }
    if (E0 === 0) return P.verify(A0) ? A0.slice() : null;
    rngState = 987654;
    const z1 = new Uint32Array(P.N), z2 = new Uint32Array(P.N);
    for (let i = 0; i < P.N; i++) { z1[i] = (rnd() * 4294967296) >>> 0; z2[i] = (rnd() * 4294967296) >>> 0; }
    const heap = [];
    const scoreOf = (nd) => nd.E + nd.depth * 0.35;
    const hpush = (nd) => { heap.push(nd); let i = heap.length - 1; while (i > 0) { const par = (i - 1) >> 1; if (scoreOf(heap[par]) <= scoreOf(heap[i])) break; const t = heap[par]; heap[par] = heap[i]; heap[i] = t; i = par; } };
    const hpop = () => { const top = heap[0]; const last = heap.pop(); if (heap.length) { heap[0] = last; let i = 0; for (;;) { const l = 2 * i + 1, r = l + 1; let m = i; if (l < heap.length && scoreOf(heap[l]) < scoreOf(heap[m])) m = l; if (r < heap.length && scoreOf(heap[r]) < scoreOf(heap[m])) m = r; if (m === i) break; const t = heap[m]; heap[m] = heap[i]; heap[i] = t; i = m; } } return top; };
    const seen = new Map();
    hpush({ E: E0, depth: 0, flips: [], costs: costs0, h1: 0, h2: 0 });
    seen.set('0:0', 0);
    const A = A0.slice();
    let nodes = 0;
    while (heap.length && P.work < sliceBudget) {
      const nd = hpop();
      nodes++;
      if (nd.depth >= 24) continue;
      A.set(A0);
      for (const i of nd.flips) A[i] = A[i] === 1 ? 2 : 1;
      // branch on the violated line with the smallest cost (cheapest to fix)
      let bestLi = -1, bestCost = Infinity;
      for (let li = 0; li < P.nLines; li++) if (nd.costs[li] > 0 && nd.costs[li] < bestCost) { bestCost = nd.costs[li]; bestLi = li; }
      if (bestLi < 0) continue;
      let bestComps = lineCompletions(A, bestLi, bestCost + 2, 48);
      if (!bestComps.length) continue;
      // rank: fewer flips first, then flip low-confidence cells first
      bestComps.sort((a, b) => a.length - b.length || a.reduce((s, i) => s + Math.abs(rBeliefs[i]), 0) - b.reduce((s, i) => s + Math.abs(rBeliefs[i]), 0));
      bestComps = bestComps.slice(0, 14);
      for (const comp of bestComps) {
        if (P.work > sliceBudget) break;
        if (comp.length === 0) continue;
        const affected = new Set([bestLi]);
        for (const i of comp) affected.add(bestLi < P.H ? P.H + (i % P.W) : (i / P.W) | 0);
        for (const i of comp) A[i] = A[i] === 1 ? 2 : 1;
        const ncosts = nd.costs.slice();
        let nE = nd.E;
        for (const li of affected) { const c = lineCostOf(P, A, grid, li); nE += c - ncosts[li]; ncosts[li] = c; }
        let h1 = nd.h1, h2 = nd.h2;
        for (const i of comp) { h1 ^= z1[i]; h2 ^= z2[i]; }
        if (nE === 0) { if (P.verify(A)) return A.slice(); }
        else if (nE <= E0 + 4) {
          const key = h1 + ':' + h2;
          const prev = seen.get(key);
          if (prev === undefined || nd.depth + 1 < prev) {
            seen.set(key, nd.depth + 1);
            // merge flips (toggle)
            const flipSet = new Set(nd.flips);
            for (const i of comp) { if (flipSet.has(i)) flipSet.delete(i); else flipSet.add(i); }
            hpush({ E: nE, depth: nd.depth + 1, flips: [...flipSet], costs: ncosts, h1, h2 });
          }
        }
        for (const i of comp) A[i] = A[i] === 1 ? 2 : 1;
      }
    }
    return null;
  };
  let lsBest = null;
  const lsBests = [];
  const lsRound = (seed, lsFrac, bel = rBeliefs, tempScale = 1) => {
    const ls = localSearch(P, grid, bel, Math.min(budget, P.work + (budget - P.work) * lsFrac), seed + variant * 1000003, tempScale);
    if (ls.E === 0 && P.verify(ls.grid)) return ls.grid;
    lsBests.push(ls);
    if (!lsBest || ls.E < lsBest.E) lsBest = ls;
    let A2 = ls.grid;
    if (ls.E <= 24) {
      A2 = ls.grid.slice();
      const pf = pairFlip(A2, Math.min(budget, P.work + (budget - P.work) * 0.06));
      if (pf) return pf;
      const rd = repairDFS(A2, Math.min(budget, P.work + (budget - P.work) * (ls.E <= 10 ? 0.45 : 0.3)));
      if (rd) return rd;
      const cs = completionSearch(A2, Math.min(budget, P.work + (budget - P.work) * 0.35));
      if (cs) return cs;
      const fs = flipSearch(A2, Math.min(budget, P.work + (budget - P.work) * 0.15));
      if (fs) return fs;
      }
    return null;
  };
  {
    const s1 = lsRound(424242, 0.16);
    if (s1) return { grid: s1, solved: true, work: P.work, P, bestU: 0, nodes: ctx.nodes, E: 0 };
  }
  if (P.work < budget && lsBest) {
    const sol = focusDFS(grid, lsBest.grid, Math.min(budget, P.work + (budget - P.work) * 0.34));
    if (sol) return { grid: sol, solved: true, work: P.work, P, bestU: 0, nodes: ctx.nodes, E: 0 };
    }
  if (P.work < budget) {
    const s2 = lsRound(777001, 0.22, altBeliefs, 1.45);
    if (s2) return { grid: s2, solved: true, work: P.work, P, bestU: 0, nodes: ctx.nodes, E: 0 };
  }
  if (P.work < budget && lsBest) {
    // Consensus LNS: fix cells where the BP voters (plain + two reinforced
    // schedules) and the LS bests agree; on contradiction/proven-unsat,
    // unfix conflict cells and retry.
    const A = lsBest.grid;
    const fixedVal = new Int8Array(P.N);
    for (let i = 0; i < P.N; i++) {
      if (grid[i] !== 0) continue;
      let score = 0, minAbs = Infinity;
      for (const bv of bpVoters) { score += bv[i] >= 0 ? 1 : -1; minAbs = Math.min(minAbs, Math.abs(bv[i])); }
      for (const lb of lsBests) score += lb.grid[i] === 1 ? 1 : -1;
      const need = bpVoters.length + lsBests.length - 1;
      if (Math.abs(score) >= need && minAbs >= 1.2 && (A[i] === 1) === (score > 0)) fixedVal[i] = A[i];
    }
    const unfixCount = lsBest.E > 24 ? 45 : lsBest.E > 12 ? 32 : 22;
    const free = new Uint8Array(P.N);
    const prov = new Int32Array(P.N);
    const lnsBudget = Math.min(budget, P.work + (budget - P.work) * 0.45);
    let lnsSolved = null;
    for (let iter = 0; iter < 26 && P.work < lnsBudget; iter++) {
      const g = grid.slice();
      const seeds = new Set();
      prov.fill(-1);
      for (let i = 0; i < P.N; i++) {
        if (g[i] !== 0) { prov[i] = -2; continue; }
        if (fixedVal[i] !== 0 && !free[i]) { g[i] = fixedVal[i]; prov[i] = -3; seeds.add((i / P.W) | 0); seeds.add(P.H + (i % P.W)); }
      }
      P.prov = prov;
      const pr = P.propagate(g, [...seeds], lnsBudget);
      P.prov = null;
      if (pr === 1) {
        if (P.unknowns(g) === 0) { if (P.verify(g)) lnsSolved = g; break; }
        ctx.guide = A; ctx.guideWeight = 0.8; ctx.provenUnsat = false;
        const sol = dfs(P, g, Math.min(lnsBudget, P.work + (lnsBudget - P.work) * 0.4), ctx);
        ctx.guide = null; ctx.guideWeight = 0.4;
        if (sol) { lnsSolved = sol; break; }
        // unfix lowest-belief consensus cells (prefer lines with unknowns)
        const cand = [];
        for (let i = 0; i < P.N; i++) if (prov[i] === -3 && !free[i]) cand.push([Math.min(Math.abs(beliefs[i]), Math.abs(reinfBeliefs[i])), i]);
        cand.sort((a, b) => a[0] - b[0]);
        if (!cand.length) break;
        for (let t = 0; t < Math.min(unfixCount, cand.length); t++) free[cand[t][1]] = 1;
        continue;
      }
      if (pr !== 0) break;
      const bl = P.badLine;
      const L = bl < P.H ? P.W : P.H;
      const conflictLines = new Set([bl]);
      for (let p = 0; p < L; p++) { const gi = P.cellIndex(bl, p); if (prov[gi] >= 0) conflictLines.add(prov[gi]); }
      const cand = [];
      for (const li of conflictLines) {
        const LL = li < P.H ? P.W : P.H;
        for (let p = 0; p < LL; p++) { const gi = P.cellIndex(li, p); if (prov[gi] === -3 && !free[gi]) cand.push([Math.min(Math.abs(beliefs[gi]), Math.abs(reinfBeliefs[gi])), gi]); }
      }
      cand.sort((a, b) => a[0] - b[0]);
      if (!cand.length) break;
      for (let t = 0; t < Math.min(unfixCount, cand.length); t++) free[cand[t][1]] = 1;
    }
    if (lnsSolved) return { grid: lnsSolved, solved: true, work: P.work, P, bestU: 0, nodes: ctx.nodes };
    }
  if (P.work < budget) {
    const sol = bpDecimate(P, grid, Math.min(budget, P.work + (budget - P.work) * 0.4), ctx);
    if (sol) return { grid: sol, solved: true, work: P.work, P, bestU: 0, nodes: ctx.nodes, E: 0 };
    }
  if (P.work < budget) {
    const s3 = lsRound(313131, 0.3, rBeliefs, 0.7);
    if (s3) return { grid: s3, solved: true, work: P.work, P, bestU: 0, nodes: ctx.nodes, E: 0 };
  }
  if (P.work < budget && lsBest && lsBest.E <= 28) {
    const lc = lsComplete(P, grid, rBeliefs, Math.min(budget, P.work + (budget - P.work) * 0.35), 5150 + variant * 1000003);
    if (lc.E === 0 && P.verify(lc.grid)) return { grid: lc.grid, solved: true, work: P.work, P, bestU: 0, nodes: ctx.nodes, E: 0 };
    lsBests.push(lc);
    if (lc.E < lsBest.E) lsBest = lc;
    if (lc.E <= 24) {
      const A2 = lc.grid.slice();
      const pf = pairFlip(A2, Math.min(budget, P.work + (budget - P.work) * 0.08));
      if (pf) return { grid: pf, solved: true, work: P.work, P, bestU: 0, nodes: ctx.nodes, E: 0 };
      const cs = completionSearch(A2, Math.min(budget, P.work + (budget - P.work) * 0.3));
      if (cs) return { grid: cs, solved: true, work: P.work, P, bestU: 0, nodes: ctx.nodes, E: 0 };
      const rd = repairDFS(A2, Math.min(budget, P.work + (budget - P.work) * 0.4));
      if (rd) return { grid: rd, solved: true, work: P.work, P, bestU: 0, nodes: ctx.nodes, E: 0 };
    }
  }
  if (P.work < budget && lsBest) {
    ctx.restart = 1; rngState = 13579 + variant * 7919;
    const sol = focusDFS(grid, lsBest.grid, Math.min(budget, P.work + (budget - P.work) * 0.5));
    ctx.restart = 0;
    if (sol) return { grid: sol, solved: true, work: P.work, P, bestU: 0, nodes: ctx.nodes, E: 0 };
    }
  // final DFS with randomized restarts
  for (let attempt = 0; P.work < budget && attempt < 4; attempt++) {
    ctx.restart = attempt === 0 ? 0 : attempt;
    rngState = 246813579 + attempt * 104729 + variant * 1299709;
    const slice = attempt === 3 ? budget : Math.min(budget, P.work + (budget - P.work) * 0.45);
    const sol = dfs(P, grid, slice, ctx);
    if (sol) return { grid: sol, solved: true, work: P.work, P, bestU: 0, nodes: ctx.nodes, E: 0 };
    if (ctx.provenUnsat) break;
  }
  ctx.restart = 0;
  if (lsBest) return { grid: lsBest.grid, solved: false, work: P.work, P, bestU: ctx.bestU, nodes: ctx.nodes, E: lsBest.E };
  return { grid: ctx.best, solved: false, work: P.work, P, bestU: ctx.bestU, nodes: ctx.nodes, E: rE };
}

// ---------- main ----------
const TOTAL_BUDGET = 980_000_000;
function main() {
  const ids = readdirSync(IN).sort().filter(id => { try { return existsSync(join(IN, id, 'puzzle.txt')); } catch { return false; } });
  const puzzles = ids.map(id => ({ id, p: parsePuzzle(readFileSync(join(IN, id, 'puzzle.txt'), 'utf8')) }));
  const results = new Map();
  const order = puzzles.map((q, i) => i).sort((a, b) => (puzzles[a].p.W * puzzles[a].p.H) - (puzzles[b].p.W * puzzles[b].p.H));
  const weight = (q) => Math.pow(q.p.W * q.p.H, 0.85);
  const runOne = (q, share, variant = 0) => {
        let res;
    try { res = solvePuzzle(q.p, share, variant); }
    catch (e) { res = { grid: new Int8Array(q.p.W * q.p.H), solved: false, work: share, bestU: -1, nodes: 0 }; }
    return res;
  };
  // Pass 1: 55% of the budget by weight, roll-forward.
  let remaining = TOTAL_BUDGET * 0.55;
  for (const idx of order) {
    const q = puzzles[idx];
    const pending = puzzles.filter(x => !results.has(x.id));
    const wsum = pending.reduce((s, x) => s + weight(x), 0);
    const share = Math.max(4_000_000, remaining * weight(q) / wsum);
    const res = runOne(q, share, 0);
    remaining -= Math.min(share, res.work ?? share);
    if (remaining < 0) remaining = 0;
    results.set(q.id, res);
  }
  // Pass 2: everything left goes to unsolved puzzles, closest first (lowest
  // local-search energy), each with a large sequential share and a different
  // variant (seeds/schedules) so the rerun explores differently.
  let pool = TOTAL_BUDGET - [...results.values()].reduce((s, r) => s + (r.work ?? 0), 0);
  const closeness = (q) => { const r = results.get(q.id); return (r.E !== undefined && r.E !== null && r.E < 1e8) ? r.E : (r.bestU ?? 1e9) / 20; };
  const unsolved = order.map(i => puzzles[i]).filter(q => !results.get(q.id).solved)
    .sort((a, b) => closeness(a) - closeness(b) || (b.p.W * b.p.H) - (a.p.W * a.p.H));
  if (unsolved.length && pool > 5_000_000) {
    for (const q of unsolved) {
      if (pool <= 0) break;
      const share = Math.max(25_000_000, pool * 0.55);
      const res = runOne(q, share, q.p.W * q.p.H > 2600 ? 1 : 0);
      pool -= Math.min(share, res.work ?? share);
      const prev = results.get(q.id);
      const eOf = (r) => (r.E !== undefined && r.E !== null && r.E < 1e8) ? r.E : (r.bestU ?? 1e9) / 20;
      if (res.solved || eOf(res) < eOf(prev)) results.set(q.id, res);
    }
  }
  for (const q of puzzles) {
    const res = results.get(q.id);
    const { W, H } = q.p;
    const rows = [];
    for (let y = 0; y < H; y++) { let s = ''; for (let x = 0; x < W; x++) s += res.grid[y * W + x] === 1 ? '#' : '.'; rows.push(s); }
    mkdirSync(join(OUT, q.id), { recursive: true });
    writeFileSync(join(OUT, q.id, 'solution.txt'), rows.join('\n') + '\n');
  }
}
main();
