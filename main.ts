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
    this.dpCache = new Map();
    this.costCache = new Map();
    let _zs = 987654321;
    const _lcg = () => { _zs = (_zs * 1103515245 + 12345) & 0x7fffffff; return _zs; };
    this.zc1 = new Uint32Array(maxL * 3); this.zc2 = new Uint32Array(maxL * 3);
    for (let i = 0; i < maxL * 3; i++) { this.zc1[i] = (_lcg() * 65536 + _lcg()) >>> 0; this.zc2[i] = (_lcg() * 65536 + _lcg()) >>> 0; }
    this.zk1 = new Uint32Array(maxL * 4); this.zk2 = new Uint32Array(maxL * 4);
    for (let i = 0; i < maxL * 4; i++) { this.zk1[i] = (_lcg() * 65536 + _lcg()) >>> 0; this.zk2[i] = (_lcg() * 65536 + _lcg()) >>> 0; }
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
  solveDP(line, L, li = -1) {
    const { S, nextF, nextE, accept } = line;
    let cacheKey = null;
    if (li >= 0) {
      let h1 = 0, h2 = 0;
      for (let pp = 0; pp < L; pp++) { const idx = pp * 3 + this.cells[pp]; h1 ^= this.zc1[idx]; h2 ^= this.zc2[idx]; }
      cacheKey = li + ':' + h1 + ':' + h2;
      const hit = this.dpCache.get(cacheKey);
      if (hit) {
        this.work += L * 3;
        if (!hit.ok) return { ok: false, log: -1e18 };
        this.marg.set(hit.marg); this.forced.set(hit.forced);
        return { ok: true, log: hit.log };
      }
    }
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
      if (nc === 0) { if (cacheKey) { if (this.dpCache.size > 300000) this.dpCache.clear(); this.dpCache.set(cacheKey, { ok: false }); } return { ok: false, log: -1e18 }; }
    }
    const fL = L * S;
    let total = 0;
    for (const a of accept) if (actStamp[fL + a] === dpGen) total += F[fL + a];
    if (!(total > 0)) { if (cacheKey) { if (this.dpCache.size > 300000) this.dpCache.clear(); this.dpCache.set(cacheKey, { ok: false }); } return { ok: false, log: -1e18 }; }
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
    const _log = Math.log(total);
    if (cacheKey) { if (this.dpCache.size > 300000) this.dpCache.clear(); this.dpCache.set(cacheKey, { ok: true, log: _log, marg: this.marg.slice(0, L), forced: this.forced.slice(0, L) }); }
    return { ok: true, log: _log };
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
      const r = this.solveDP(this.lines[li], L, li);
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
function beliefProp(P, grid, budget, maxRounds, reinf = 0, reinfStart = 30, initMsgs = null, damp = 0.5) {
  const { W, H, N } = P;
  const rowMsg = initMsgs ? initMsgs.rowMsg.slice() : new Float64Array(N);
  const colMsg = initMsgs ? initMsgs.colMsg.slice() : new Float64Array(N);
  for (let i = 0; i < N; i++) {
    if (grid[i] === 1) { rowMsg[i] = 12.5; colMsg[i] = 12.5; }
    else if (grid[i] === 2) { rowMsg[i] = -12.5; colMsg[i] = -12.5; }
  }
  const DAMP = damp;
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
  let h1 = 0, h2 = 0;
  for (let p = 0; p < L; p++) { const idx = p * 4 + (P.cells[p] === 1 ? 0 : 1) + (P.locked[p] ? 2 : 0); h1 ^= P.zk1[idx]; h2 ^= P.zk2[idx]; }
  const key = li + ':' + h1 + ':' + h2;
  const hit = P.costCache.get(key);
  if (hit !== undefined) { P.work += L * 3; return hit; }
  const c = P.minCost(P.lines[li], L);
  if (P.costCache.size > 400000) P.costCache.clear();
  P.costCache.set(key, c);
  return c;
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
      if (sinceImprove > 1600) {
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
    if (sinceImprove > 1600) {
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
  let th1 = 0, th2 = 0;
  for (let i = 0; i < N; i++) { if (A[i] === 1) th1 ^= z1[i]; else th2 ^= z2[i]; }
  const tabu = new Map();
  let iterNo = 0;
  const flip = (i) => { A[i] = A[i] === 1 ? 2 : 1; lineHash[(i / W) | 0] ^= (z1[i] ^ z2[i]); lineHash[H + (i % W)] ^= (z1[i] ^ z2[i]); th1 ^= z1[i]; th2 ^= z2[i]; };
  const hashAfter = (flips) => { let a = th1, b = th2; for (const i of flips) { a ^= z1[i]; b ^= z2[i]; } return a + ':' + b; };
  const isTabu = (flips, nE) => { if (nE < bestE) return false; const exp = tabu.get(hashAfter(flips)); return exp !== undefined && exp > iterNo; };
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
  const applyFlips = (flips, nE, nc) => { tabu.set(th1 + ':' + th2, iterNo + 220); if (tabu.size > 60000) tabu.clear(); for (const i of flips) flip(i); for (const [li, c] of nc) costs[li] = c; E = nE; };
  let since = 0, restarts = 0;
  const violated = [];
  while (P.work < budget) {
    if (E === 0) { if (P.verify(A)) return { grid: A.slice(), E: 0 }; }
    since++; iterNo++;
    violated.length = 0;
    let tot = 0;
    for (let li = 0; li < P.nLines; li++) if (costs[li] > 0) { violated.push(li); tot += costs[li]; }
    if (!violated.length) break;
    let pick = rnd() * tot, li = violated[0];
    for (const v of violated) { pick -= costs[v]; if (pick <= 0) { li = v; break; } }
    const r = rnd();
    if (r < 0.14 && E <= 20) {
      // rectangle swap anchored at the violated line
      let doneRect = false;
      for (let t = 0; t < 30 && !doneRect; t++) {
        let r1, r2, c1, c2;
        if (li >= H) { c1 = li - H; r1 = (rnd() * H) | 0; r2 = (rnd() * H) | 0; c2 = (rnd() * W) | 0; }
        else { r1 = li; c1 = (rnd() * W) | 0; r2 = (rnd() * H) | 0; c2 = (rnd() * W) | 0; }
        if (r1 === r2 || c1 === c2) continue;
        const cells4 = [r1 * W + c1, r1 * W + c2, r2 * W + c1, r2 * W + c2];
        if (cells4.some(i => grid[i] !== 0)) continue;
        if (!(A[cells4[0]] === A[cells4[3]] && A[cells4[1]] === A[cells4[2]] && A[cells4[0]] !== A[cells4[1]])) continue;
        const [nE, nc] = evalFlips(cells4);
        const dE = nE - E;
        if (!isTabu(cells4, nE) && (dE < 0 || (dE === 0 && rnd() < 0.75) || rnd() < 0.03)) applyFlips(cells4, nE, nc);
        doneRect = true;
      }
      if (doneRect) { if (E < bestE) { bestE = E; bestA = A.slice(); since = 0; } continue; }
    }
    if (r < 0.55) {
      const comps = lineCompletionsTop(P, A, grid, li, costs[li] + 3, 24);
      if (comps.length) {
        const scored = comps.map(c => [evalFlips(c)[0], c]).sort((a, b) => a[0] - b[0]);
        const idx = rnd() < 0.6 ? 0 : (rnd() * Math.min(5, scored.length)) | 0;
        const [nE, comp] = scored[idx];
        const dE = nE - E;
        if (!isTabu(comp, nE) && (dE <= 0 || rnd() < Math.exp(-dE / temp()))) { const [, nc] = evalFlips(comp); applyFlips(comp, nE, nc); }
      }
    } else if (r < 0.75) {
      const rep = lineRepair(P, A, grid, li);
      const LL = li < H ? W : H;
      const flips = [];
      for (let p = 0; p < LL; p++) { const gi = P.cellIndex(li, p); if (A[gi] !== rep[p] && grid[gi] === 0) flips.push(gi); }
      if (flips.length) {
        const [nE, nc] = evalFlips(flips);
        const dE = nE - E;
        if (!isTabu(flips, nE) && (dE <= 0 ? (dE < 0 || rnd() < 0.6) : rnd() < Math.exp(-dE / temp()))) applyFlips(flips, nE, nc);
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
      if (bI >= 0 && !isTabu([bI], bNE) && (bD <= 0 || rnd() < Math.exp(-bD / temp()))) applyFlips([bI], bNE, bNc);
    }
    if (E < bestE) { bestE = E; bestA = A.slice(); since = 0; }
    if (since > 3000) {
      restarts++; since = 0;
      A.set(bestA); initHash(); th1 = 0; th2 = 0; for (let i = 0; i < N; i++) { if (A[i] === 1) th1 ^= z1[i]; else th2 ^= z2[i]; }
      for (let t = 0; t < 5; t++) {
        const v = [];
        for (let l2 = 0; l2 < P.nLines; l2++) if (costs[l2] > 0) v.push(l2);
        if (!v.length) break;
        const l2 = v[(rnd() * v.length) | 0];
        const comps = lineCompletionsTop(P, A, grid, l2, costs[l2] + 2, 12);
        if (comps.length) { const c = comps[(rnd() * comps.length) | 0]; for (const i of c) flip(i); }
      }
      // segment perturbation: flip a contiguous run in a violated line
      {
        const v = [];
        for (let l2 = 0; l2 < P.nLines; l2++) if (costs[l2] > 0) v.push(l2);
        if (v.length) {
          const l2 = v[(rnd() * v.length) | 0];
          const LL = l2 < H ? W : H;
          const start = (rnd() * LL) | 0, len = 5 + ((rnd() * 12) | 0);
          for (let pp = start; pp < Math.min(LL, start + len); pp++) { const gi = P.cellIndex(l2, pp); if (grid[gi] === 0) flip(gi); }
        }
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

function allComponents(P, grid) {
  const { W, H } = P;
  const seenR = new Uint8Array(H), seenC = new Uint8Array(W);
  const comps = [];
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
    comps.push({ cells, lines });
  }
  return comps;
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
  let anyCut = false;
  while (stack.length) {
    if (P.work > budget) return null;
    const fr = stack[stack.length - 1];
    if (fr.idx >= fr.children.length) { if (!fr.cut) ctx.deadSet.add(hashGrid(fr.grid)); else anyCut = true; stack.pop(); if (stack.length && fr.cut) stack[stack.length - 1].cut = true; continue; }
    const ch = fr.children[fr.idx++];
    ctx.nodes++;
    const gg = applyChild(fr.grid, ch);
    if (gg === 'cut') { fr.cut = true; anyCut = true; continue; }
    if (!gg) continue;
    if (ctx.deadSet.has(hashGrid(gg))) continue;
    const ent = enterNode(gg, fr.depth + 1);
    if (ent.solved) return ent.solved;
    if (ent.dead) { ctx.deadSet.add(hashGrid(gg)); continue; }
    stack.push({ grid: gg, children: ent.children, idx: 0, depth: fr.depth + 1, cut: false });
  }
  ctx.provenUnsat = !anyCut;
  return null;
}

// BP-guided cell-branching DPLL with nogood learning: cheap nodes
// (propagation only, probing only when few unknowns remain), branch on the
// most uncertain cell of the most constrained line in the smallest
// component, value order by belief sign. On contradiction, conflict
// analysis over line-forcing provenance yields a nogood (a set of decisions
// that cannot hold together); nogoods persist across restarts, prune nodes
// and unit-force cells. Restarts with deterministic noise.
function cellDFS(P, grid0, budget, ctx, nodeCap) {
  const beliefs = ctx.beliefs;
  if (!ctx.deadSet) {
    ctx.deadSet = new Set();
    let s0 = 1234567;
    const lcg = () => { s0 = (s0 * 1103515245 + 12345) & 0x7fffffff; return s0; };
    ctx.z1 = new Uint32Array(P.N); ctx.z2 = new Uint32Array(P.N);
    for (let i = 0; i < P.N; i++) { ctx.z1[i] = (lcg() * 65536 + lcg()) >>> 0; ctx.z2[i] = (lcg() * 65536 + lcg()) >>> 0; }
  }
  if (!ctx.nogoods) { ctx.nogoods = []; ctx.nogoodKeys = new Set(); ctx.nogoodsByCell = new Map(); ctx.activity = new Float64Array(P.N); ctx.learnCount = 0; ctx.phase = new Int8Array(P.N); }
  const hashGrid = (g) => { let a = 0, b = 0; for (let i = 0; i < P.N; i++) { if (g[i] === 1) a ^= ctx.z1[i]; else if (g[i] === 2) b ^= ctx.z2[i]; } return a + ':' + b; };
  const noise = ctx.restart > 0 ? 0.9 : 0;
  const lineCells = (li) => { const L = li < P.H ? P.W : P.H; const out = []; for (let pp = 0; pp < L; pp++) out.push(P.cellIndex(li, pp)); return out; };
  const storeNogood = (lits) => {
    if (!lits.length || lits.length > 220) return -1;
    for (const [c] of lits) ctx.activity[c] += 1;
    if (++ctx.learnCount % 400 === 0) for (let i = 0; i < P.N; i++) ctx.activity[i] *= 0.92;
    lits.sort((a, b) => a[0] - b[0]);
    const key = lits.map(([c, v]) => c + '=' + v).join(',');
    if (ctx.nogoodKeys.has(key)) return ctx.nogoods.findIndex(ng => ng.map(([c, v]) => c + '=' + v).join(',') === key);
    ctx.nogoodKeys.add(key);
    const idx = ctx.nogoods.length;
    ctx.nogoods.push(lits);
    for (const [c] of lits) {
      let arr = ctx.nogoodsByCell.get(c);
      if (!arr) { arr = []; ctx.nogoodsByCell.set(c, arr); }
      arr.push(idx);
    }
    if (ctx.nogoods.length > 24000) {
      const keep = ctx.nogoods.filter(ng => ng.length <= 10);
      ctx.nogoods = keep.length > 4000 ? keep : ctx.nogoods.slice(-12000);
      ctx.nogoodKeys = new Set(ctx.nogoods.map(ng => ng.map(([c, v]) => c + '=' + v).join(',')));
      ctx.nogoodsByCell = new Map();
      ctx.nogoods.forEach((ng, i) => { for (const [c] of ng) { let arr = ctx.nogoodsByCell.get(c); if (!arr) { arr = []; ctx.nogoodsByCell.set(c, arr); } arr.push(i); } });
    }
    return idx;
  };
  // 1-UIP conflict analysis: start from the bad line's assignments and
  // resolve away current-level literals via their forcing lines until one
  // current-level literal remains. The resulting assignment set is a valid
  // nogood in any context (line-forcing implications are universal).
  const learnNogood = (g, prov, provNg, level, badLine, curLevel, decisionCell, initLits = null) => {
    const C = new Map();
    if (initLits) { for (const [c, v] of initLits) if (g[c] === v) C.set(c, v); }
    else for (const c of lineCells(badLine)) if (g[c] !== 0) C.set(c, g[c]);
    for (let iter = 0; iter < 600; iter++) {
      let curCount = 0, pick = -1, pickLevel = -1;
      for (const c of C.keys()) {
        if (level[c] === curLevel) curCount++;
        if (c !== decisionCell && (prov[c] >= 0 || prov[c] === -4) && level[c] >= pickLevel) { pick = c; pickLevel = level[c]; }
      }
      if (pick < 0) break;
      if (curCount <= 1 && C.size <= 24) break;
      C.delete(pick);
      if (prov[pick] >= 0) {
        for (const cc of lineCells(prov[pick])) if (cc !== pick && g[cc] !== 0) C.set(cc, g[cc]);
      } else {
        const ng = ctx.nogoods[provNg[pick]];
        if (!ng) break;
        for (const [cc, vv] of ng) if (cc !== pick) C.set(cc, vv);
      }
      if (C.size > 200) break;
    }
    P.work += 300 + C.size * 8;
    const lits = [...C.entries()];
    const idx = storeNogood(lits);
    if (idx < 0 || !lits.length) return null;
    // UIP lit: the (unique, ideally) current-level lit; else decisionCell
    let uip = null;
    for (const [c, v] of lits) if (level[c] === curLevel && (uip === null || c === decisionCell)) uip = [c, v];
    if (!uip) return null;
    let backLevel = 0;
    for (const [c] of lits) if (c !== uip[0] && level[c] > backLevel) backLevel = level[c];
    return { idx, uipCell: uip[0], uipVal: uip[1], backLevel, curLevel };
  };
  const chooseCell = (g) => {
    const comp = smallestComponent(P, g);
    if (!comp) return -1;
    if (ctx.focus) {
      let fcount = 0;
      for (const c of comp.cells) if (ctx.focus[c]) fcount++;
      let fcell = -1, fscore = Infinity;
      for (const c of comp.cells) {
        if (!ctx.focus[c]) continue;
        const bel = beliefs ? Math.abs(beliefs[c]) : 2;
        const im = ctx.impacts && ctx.impacts[c] >= 0 ? ctx.impacts[c] : 0;
        const sc = fcount > 150 ? (bel * 0.35 - ctx.activity[c] * 2 - im * 0.08 + (noise ? rnd() * noise : 0)) : (bel + (noise ? rnd() * noise : 0));
        if (sc < fscore) { fscore = sc; fcell = c; }
      }
      if (fcell >= 0) return fcell;
    }
    let cell = -1, bestScore = -Infinity;
    for (const c of comp.cells) {
      const bel = beliefs ? Math.abs(beliefs[c]) : Math.abs((P.rowMarg[c] + P.colMarg[c]) - 1) * 4;
      const im = ctx.impacts && ctx.impacts[c] >= 0 ? ctx.impacts[c] : 0;
      const sc = ctx.activity[c] * 2 + im * 0.08 - bel * 0.35 - 0.015 * (P.lineLog[(c / P.W) | 0] + P.lineLog[P.H + (c % P.W)]) + (noise ? rnd() * noise * 2 : 0);
      if (sc > bestScore) { bestScore = sc; cell = c; }
    }
    return cell;
  };
  // Nogood scan over candidate nogoods touching delta cells: returns
  // 'dead' if a nogood is violated, forces unit literals (returns list of
  // forced [cell, ngIdx]) otherwise.
  const nogoodScan = (g, delta) => {
    const cand = new Set();
    for (const c of delta) { const arr = ctx.nogoodsByCell.get(c); if (arr) for (const i of arr) cand.add(i); }
    P.work += cand.size * 15;
    const forces = [];
    const forcedBy = new Map();
    for (const i of cand) {
      const ng = ctx.nogoods[i];
      let unassigned = -1, unVal = 0, match = true;
      for (const [c, v] of ng) {
        if (g[c] === 0) { if (unassigned >= 0) { match = false; break; } unassigned = c; unVal = v; }
        else if (g[c] !== v) { match = false; break; }
      }
      if (!match) continue;
      if (unassigned < 0) return { deadNg: i };
      const fv = unVal === 1 ? 2 : 1;
      const prev = forcedBy.get(unassigned);
      if (prev && prev[0] !== fv) return { conflictPair: [prev[1], i, unassigned] };
      forcedBy.set(unassigned, [fv, i]);
      forces.push([unassigned, fv, i]);
    }
    return forces;
  };
  const enterNode = (g, prov, provNg, level, depth, delta, decisionCell) => {
    // nogood unit-forcing loop
    for (let round = 0; round < 10; round++) {
      if (!delta.length) break;
      const scan = nogoodScan(g, delta);
      if (!Array.isArray(scan)) {
        let L = null;
        if (scan.deadNg !== undefined) L = learnNogood(g, prov, provNg, level, -1, depth, decisionCell, ctx.nogoods[scan.deadNg]);
        else if (scan.conflictPair) {
          const [i1, i2, cc] = scan.conflictPair;
          const uni = new Map();
          for (const [c, v] of ctx.nogoods[i1]) if (c !== cc) uni.set(c, v);
          for (const [c, v] of ctx.nogoods[i2]) if (c !== cc) uni.set(c, v);
          L = learnNogood(g, prov, provNg, level, -1, depth, decisionCell, [...uni.entries()]);
        }
        return { dead: true, conflict: L };
      }
      if (!scan.length) break;
      const seeds = new Set();
      let conflict = false;
      for (const [c, v, ngi] of scan) {
        if (g[c] === 0) { g[c] = v; prov[c] = -4; provNg[c] = ngi; level[c] = depth; seeds.add((c / P.W) | 0); seeds.add(P.H + (c % P.W)); }
        else if (g[c] !== v) conflict = true;
      }
      if (conflict) return { dead: true };
      if (!seeds.size) break;
      const before = g.slice();
      P.prov = prov;
      const r = P.propagate(g, [...seeds], budget);
      P.prov = null;
      if (r === 0) { const L = learnNogood(g, prov, provNg, level, P.badLine, depth, decisionCell); return { dead: true, conflict: L }; }
      if (r === -1) break;
      delta = [];
      for (let i = 0; i < P.N; i++) if (g[i] !== before[i]) { delta.push(i); level[i] = depth; }
    }
    let u = P.unknowns(g);
    if (u < ctx.bestU) { ctx.bestU = u; ctx.best = g.slice(); }
    if (u === 0) return { solved: P.verify(g) ? g : null, dead: !P.verify(g) };
    if (!ctx.noProbe && u > 150 && depth <= 2 && ctx.focus) {
      const before = g.slice();
      const slice = Math.min(budget, P.work + Math.min(3_500_000, Math.max(300000, (budget - P.work) * 0.05)));
      const pr = probe(P, g, slice, ctx.impacts, 60, 40, ctx.focus);
      for (let i = 0; i < P.N; i++) if (g[i] !== before[i]) { prov[i] = -3; level[i] = depth; }
      if (pr === 0) return { dead: true };
      u = P.unknowns(g);
      if (u < ctx.bestU) { ctx.bestU = u; ctx.best = g.slice(); }
      if (u === 0) return { solved: P.verify(g) ? g : null, dead: !P.verify(g) };
    }
    if (!ctx.noProbe && u <= 150 && (u <= 80 || depth % 2 === 0)) {
      const before = g.slice();
      const slice = Math.min(budget, P.work + Math.min(u <= 80 ? 10_000_000 : 3_500_000, Math.max(200000, (budget - P.work) * 0.08)));
      const pr = probe(P, g, slice, ctx.impacts, 100000, 120, null);
      for (let i = 0; i < P.N; i++) if (g[i] !== before[i]) { prov[i] = -3; level[i] = depth; }
      if (pr === 0) return { dead: true };
      u = P.unknowns(g);
      if (u < ctx.bestU) { ctx.bestU = u; ctx.best = g.slice(); }
      if (u === 0) return { solved: P.verify(g) ? g : null, dead: !P.verify(g) };
    }
    // Block probing: trial every start of low-start blocks; if exactly
    // one start survives propagation, force it; if none, dead.
    if (!ctx.noProbe && u <= 400 && depth <= 3) {
      const comp0 = smallestComponent(P, g);
      if (comp0) {
        const candLines = comp0.lines.slice().sort((a, b) => P.lineLog[a] - P.lineLog[b]).slice(0, 4);
        let bpChanged = false;
        for (const li of candLines) {
          if (P.work > budget - 1_000_000) break;
          const line = P.lines[li];
          const L = P.extract(g, li);
          P.work += L * 9;
          const r = P.solveDP(line, L);
          if (!r.ok) return { dead: true };
          const starts = P.blockStarts(line, L);
          for (let j = 0; j < line.k; j++) {
            const st = starts[j];
            if (st.length < 2 || st.length > 10) continue;
            const survivors = [];
            for (const s0 of st) {
              const tg = g.slice();
              const seeds = new Set([li]);
              for (let pp = s0; pp < s0 + line.b[j]; pp++) { const gi = P.cellIndex(li, pp); tg[gi] = 1; seeds.add((gi / P.W) | 0); seeds.add(P.H + (gi % P.W)); }
              if (s0 > 0) { const gi = P.cellIndex(li, s0 - 1); tg[gi] = 2; seeds.add((gi / P.W) | 0); seeds.add(P.H + (gi % P.W)); }
              if (s0 + line.b[j] < L) { const gi = P.cellIndex(li, s0 + line.b[j]); tg[gi] = 2; seeds.add((gi / P.W) | 0); seeds.add(P.H + (gi % P.W)); }
              const pr = P.propagate(tg, [...seeds], budget);
              if (pr === 1 || pr === -1) survivors.push(s0);
              if (P.work > budget - 1_000_000) break;
            }
            if (!survivors.length) return { dead: true };
            if (survivors.length === 1) {
              const s0 = survivors[0];
              const seeds = new Set([li]);
              const setCell = (gi, v) => { if (g[gi] === 0) { g[gi] = v; prov[gi] = -3; level[gi] = depth; seeds.add((gi / P.W) | 0); seeds.add(P.H + (gi % P.W)); } };
              for (let pp = s0; pp < s0 + line.b[j]; pp++) setCell(P.cellIndex(li, pp), 1);
              if (s0 > 0) setCell(P.cellIndex(li, s0 - 1), 2);
              if (s0 + line.b[j] < L) setCell(P.cellIndex(li, s0 + line.b[j]), 2);
              P.prov = prov;
              const pr = P.propagate(g, [...seeds], budget);
              P.prov = null;
              if (pr === 0) return { dead: true };
              bpChanged = true;
            }
          }
        }
        if (bpChanged) {
          u = P.unknowns(g);
          if (u < ctx.bestU) { ctx.bestU = u; ctx.best = g.slice(); }
          if (u === 0) return { solved: P.verify(g) ? g : null, dead: !P.verify(g) };
        }
      }
    }
    // Block branching: if some line has a block with few possible starts,
    // branch multi-way on its placement (much stronger than cell branching
    // on plateau puzzles); CDCL learning still applies over cell literals.
    {
      const comp = smallestComponent(P, g);
      if (comp) {
        const candLines = comp.lines.filter(li => {
          if (!ctx.focus) return true;
          const L = li < P.H ? P.W : P.H;
          for (let pp = 0; pp < L; pp++) { const gi = P.cellIndex(li, pp); if (g[gi] === 0 && ctx.focus[gi]) return true; }
          return false;
        }).sort((a, b) => P.lineLog[a] - P.lineLog[b]).slice(0, 10);
        let bestBlock = null;
        for (const li of candLines) {
          const line = P.lines[li];
          const L = P.extract(g, li);
          P.work += L * 9;
          const r = P.solveDP(line, L);
          if (!r.ok) return { dead: true };
          const starts = P.blockStarts(line, L);
          for (let j = 0; j < line.k; j++) {
            const st = starts[j];
            if (st.length >= 2 && st.length <= 14 && (!bestBlock || st.length < bestBlock.starts.length)) {
              const scored = st.map(s0 => {
                let sc = 0;
                for (let pp = s0; pp < s0 + line.b[j]; pp++) { const gi = P.cellIndex(li, pp); sc += ctx.guide ? (ctx.guide[gi] === 1 ? 1 : -1) : (beliefs ? beliefs[gi] : 0); }
                if (s0 > 0) { const gi = P.cellIndex(li, s0 - 1); sc += ctx.guide ? (ctx.guide[gi] === 2 ? 1 : -1) : (beliefs ? -beliefs[gi] : 0); }
                if (s0 + line.b[j] < L) { const gi = P.cellIndex(li, s0 + line.b[j]); sc += ctx.guide ? (ctx.guide[gi] === 2 ? 1 : -1) : (beliefs ? -beliefs[gi] : 0); }
                if (noise) sc += rnd() * noise;
                return [sc, s0];
              }).sort((a, b) => b[0] - a[0] || a[1] - b[1]);
              const union = new Set();
              for (const s0 of st) { for (let pp = Math.max(0, s0 - 1); pp < Math.min(L, s0 + line.b[j] + 1); pp++) union.add(P.cellIndex(li, pp)); }
              bestBlock = { line: li, bj: j, L, starts: scored.map(([, s0]) => s0), unionCells: [...union] };
            }
          }
          if (bestBlock && bestBlock.starts.length <= 3) break;
        }
        if (bestBlock) return { block: bestBlock, order: bestBlock.starts, decisionCells: bestBlock.unionCells };
      }
    }
    const cell = chooseCell(g);
    if (cell < 0) return { solved: g };
    let v1;
    if (ctx.phase && ctx.phase[cell] && (ctx.restart || 0) >= 2) v1 = ctx.phase[cell];
    else if (ctx.guide) v1 = ctx.guide[cell];
    if ((ctx.restart || 0) >= 3 && beliefs && Math.abs(beliefs[cell]) < 2 && rnd() < 0.35) v1 = v1 === 1 ? 2 : 1;
    else if (beliefs) v1 = beliefs[cell] >= 0 ? 1 : 2;
    else v1 = (P.rowMarg[cell] + P.colMarg[cell]) >= 1 ? 1 : 2;
    return { cell, order: [v1, v1 === 1 ? 2 : 1], decisionCells: [cell] };
  };
  const applyVal = (fr, v) => {
    const gg = fr.grid.slice();
    const prov = fr.prov.slice();
    const provNg = fr.provNg.slice();
    const level = fr.level.slice();
    const curLevel = fr.depth + 1;
    gg[fr.cell] = v; prov[fr.cell] = -1; level[fr.cell] = curLevel; if (ctx.phase) ctx.phase[fr.cell] = v;
    const before = gg.slice();
    P.prov = prov;
    const r = P.propagate(gg, [(fr.cell / P.W) | 0, P.H + (fr.cell % P.W)], budget);
    P.prov = null;
    if (r === 0) { const learned = learnNogood(gg, prov, provNg, level, P.badLine, curLevel, fr.cell); return learned ? { conflict: learned } : null; }
    if (r === -1) return 'cut';
    const delta = [fr.cell];
    for (let i = 0; i < P.N; i++) if (gg[i] !== before[i]) { delta.push(i); level[i] = curLevel; }
    return { gg, prov, provNg, level, delta };
  };
  const applyBlock = (fr, s0) => {
    const gg = fr.grid.slice();
    const prov = fr.prov.slice();
    const provNg = fr.provNg.slice();
    const level = fr.level.slice();
    const curLevel = fr.depth + 1;
    const { line: li, bj, L } = fr.block;
    const line = P.lines[li];
    const sets = [];
    for (let pp = s0; pp < s0 + line.b[bj]; pp++) sets.push([P.cellIndex(li, pp), 1]);
    if (s0 > 0) sets.push([P.cellIndex(li, s0 - 1), 2]);
    if (s0 + line.b[bj] < L) sets.push([P.cellIndex(li, s0 + line.b[bj]), 2]);
    const seeds = new Set([li]);
    let decisionCell = -1;
    for (const [gi, v] of sets) {
      if (gg[gi] !== 0 && gg[gi] !== v) return null;
      if (gg[gi] === 0) { gg[gi] = v; prov[gi] = -1; level[gi] = curLevel; if (ctx.phase) ctx.phase[gi] = v; if (decisionCell < 0) decisionCell = gi; seeds.add((gi / P.W) | 0); seeds.add(P.H + (gi % P.W)); }
    }
    if (decisionCell < 0) return null;
    const before = gg.slice();
    P.prov = prov;
    const r = P.propagate(gg, [...seeds], budget);
    P.prov = null;
    if (r === 0) { const learned = learnNogood(gg, prov, provNg, level, P.badLine, curLevel, decisionCell); return learned ? { conflict: learned } : null; }
    if (r === -1) return 'cut';
    const delta = sets.map(([gi]) => gi);
    for (let i = 0; i < P.N; i++) if (gg[i] !== before[i]) { delta.push(i); level[i] = curLevel; }
    return { gg, prov, provNg, level, delta, decisionCell };
  };
  const root = grid0.slice();
  const rootProv = new Int32Array(P.N);
  for (let i = 0; i < P.N; i++) rootProv[i] = root[i] !== 0 ? -2 : 0;
  const rootProvNg = new Int32Array(P.N).fill(-1);
  const rootLevel = new Int32Array(P.N);
  if (ctx.deadSet.has(hashGrid(root))) { ctx.provenUnsat = true; return null; }
  const r0 = enterNode(root, rootProv, rootProvNg, rootLevel, 0, [], -1);
  if (r0.solved) return r0.solved;
  if (r0.dead) { ctx.deadSet.add(hashGrid(root)); ctx.provenUnsat = true; return null; }
  const stack = [{ grid: root, prov: rootProv, provNg: rootProvNg, level: rootLevel, cell: r0.cell, block: r0.block, decisionCells: r0.decisionCells || [r0.cell], order: r0.order, idx: 0, depth: 0, cut: false }];
  let nodes = 0, anyCut = false;
  while (stack.length) {
    if (P.work > budget || nodes >= nodeCap) { ctx.provenUnsat = false; return null; }
    const fr = stack[stack.length - 1];
    if (fr.idx >= fr.order.length) { if (!fr.cut) ctx.deadSet.add(hashGrid(fr.grid)); else anyCut = true; stack.pop(); if (stack.length && fr.cut) stack[stack.length - 1].cut = true; continue; }
    const v = fr.order[fr.idx++];
    nodes++; ctx.nodes++;
    const ap = fr.block ? applyBlock(fr, v) : applyVal(fr, v);
    if (ap === 'cut') { fr.cut = true; anyCut = true; continue; }
    if (!ap) continue;
    if (ap.conflict) {
      const L = ap.conflict;
      if (L.backLevel < L.curLevel && !(fr.decisionCells && fr.decisionCells.includes(L.uipCell))) {
        // backjump: pop to frame with depth == backLevel, force UIP literal
        let jumped = false;
        while (stack.length > 1 && stack[stack.length - 1].depth > L.backLevel) { stack.pop(); anyCut = true; }
        const tf = stack[stack.length - 1];
        if (tf && tf.depth === L.backLevel && tf.grid[L.uipCell] === 0) {
          const gg = tf.grid.slice(); const prov = tf.prov.slice(); const provNg = tf.provNg.slice(); const level = tf.level.slice();
          gg[L.uipCell] = L.uipVal === 1 ? 2 : 1; prov[L.uipCell] = -4; provNg[L.uipCell] = L.idx; level[L.uipCell] = L.backLevel;
          const before = gg.slice();
          P.prov = prov;
          const r = P.propagate(gg, [(L.uipCell / P.W) | 0, P.H + (L.uipCell % P.W)], budget);
          P.prov = null;
          if (r === 1) {
            const delta = [L.uipCell];
            for (let i = 0; i < P.N; i++) if (gg[i] !== before[i]) { delta.push(i); level[i] = L.backLevel; }
            const ent = enterNode(gg, prov, provNg, level, L.backLevel, delta, -1);
            if (ent.solved) return ent.solved;
            if (!ent.dead) {
              tf.grid = gg; tf.prov = prov; tf.provNg = provNg; tf.level = level; tf.cell = ent.cell; tf.block = ent.block; tf.decisionCells = ent.decisionCells || [ent.cell]; tf.order = ent.order; tf.idx = 0; tf.cut = true;
              jumped = true;
            }
          }
        }
        if (jumped) continue;
      }
      continue;
    }
    if (ctx.deadSet.has(hashGrid(ap.gg))) continue;
    const ent = enterNode(ap.gg, ap.prov, ap.provNg, ap.level, fr.depth + 1, ap.delta, ap.decisionCell !== undefined ? ap.decisionCell : fr.cell);
    if (ent.solved) return ent.solved;
    if (ent.dead) {
      ctx.deadSet.add(hashGrid(ap.gg));
      if (ent.conflict) {
        const L = ent.conflict;
        if (L.backLevel < L.curLevel && !(fr.decisionCells && fr.decisionCells.includes(L.uipCell))) {
          let jumped = false;
          while (stack.length > 1 && stack[stack.length - 1].depth > L.backLevel) { stack.pop(); anyCut = true; }
          const tf = stack[stack.length - 1];
          if (tf && tf.depth === L.backLevel && tf.grid[L.uipCell] === 0) {
            const gg = tf.grid.slice(); const prov = tf.prov.slice(); const provNg = tf.provNg.slice(); const level = tf.level.slice();
            gg[L.uipCell] = L.uipVal === 1 ? 2 : 1; prov[L.uipCell] = -4; provNg[L.uipCell] = L.idx; level[L.uipCell] = L.backLevel;
            const before = gg.slice();
            P.prov = prov;
            const r = P.propagate(gg, [(L.uipCell / P.W) | 0, P.H + (L.uipCell % P.W)], budget);
            P.prov = null;
            if (r === 1) {
              const delta = [L.uipCell];
              for (let i = 0; i < P.N; i++) if (gg[i] !== before[i]) { delta.push(i); level[i] = L.backLevel; }
              const ent2 = enterNode(gg, prov, provNg, level, L.backLevel, delta, -1);
              if (ent2.solved) return ent2.solved;
              if (!ent2.dead) {
                tf.grid = gg; tf.prov = prov; tf.provNg = provNg; tf.level = level; tf.cell = ent2.cell; tf.block = ent2.block; tf.decisionCells = ent2.decisionCells || [ent2.cell]; tf.order = ent2.order; tf.idx = 0; tf.cut = true;
                jumped = true;
              }
            }
          }
          if (jumped) continue;
        }
      }
      continue;
    }
    stack.push({ grid: ap.gg, prov: ap.prov, provNg: ap.provNg, level: ap.level, cell: ent.cell, block: ent.block, decisionCells: ent.decisionCells || [ent.cell], order: ent.order, idx: 0, depth: fr.depth + 1, cut: false });
  }
  ctx.provenUnsat = !anyCut;
  return null;
}
// Restarting wrapper: Luby-style node caps, deterministic noise per restart.
function cellDFSRestarts(P, grid0, budget, ctx) {
  const caps = [2500, 5000, 10000, 2500, 5000, 10000, 20000, 2500, 5000, 10000, 20000, 40000];
  for (let r = 0; P.work < budget; r++) {
    ctx.restart = r;
    rngState = 424243 + r * 7919;
    const cap = caps[r % caps.length] * (1 + ((r / caps.length) | 0));
    const sol = cellDFS(P, grid0, budget, ctx, cap);
    if (sol) { ctx.restart = 0; return sol; }
    if (ctx.provenUnsat) break;
    if (r > 60) break;
  }
  ctx.restart = 0;
  return null;
}

// BP-guided decimation: fix confident cells in batches, refresh BP (warm
// start) after each accepted batch, bisect batches on contradiction.
function bpDecimate(P, grid, budget, ctx) {
  const { W, H, N } = P;
  const impacts = ctx.impacts;
  const check = (g) => {
    const u = P.unknowns(g);
    if (u >= 600) return 1;
    const slice = Math.min(budget, P.work + 2_000_000);
    return probe(P, g, slice, impacts, 100000, 40);
  };
  const solve = (cur, msgs, depth) => {
    if (P.work > budget) return null;
    const u = P.unknowns(cur);
    if (u === 0) return P.verify(cur) ? cur : null;
    if (u <= 1400) {
      const pr = probe(P, cur, Math.min(budget, P.work + 3_000_000), impacts, 100000, 60);
      if (pr === 0) return null;
      if (P.unknowns(cur) === 0) return P.verify(cur) ? cur : null;
      ctx.beliefs = beliefProp(P, cur, Math.min(budget, P.work + 8_000_000), 80, 0, 30, msgs);
      const cd = cellDFSRestarts(P, cur, Math.min(budget, P.work + (budget - P.work) * 0.6), ctx);
      if (cd) return cd;
      return P.work < budget ? dfs(P, cur, budget, ctx) : null;
    }
    const bpSlice = Math.min(budget, P.work + Math.max(8_000_000, (budget - P.work) * (depth === 0 ? 0.2 : 0.07)));
    const beliefs = beliefProp(P, cur, bpSlice, depth === 0 ? 160 : 45, 0, 30, msgs);
    const order = [];
    for (let i = 0; i < N; i++) if (cur[i] === 0) order.push(i);
    order.sort((a, b) => Math.abs(beliefs[b]) - Math.abs(beliefs[a]) || a - b);
    // adaptive batch: confident head of the order, sized by belief gap
    let batchSize = 12;
    const topAbs = order.length ? Math.abs(beliefs[order[0]]) : 0;
    while (batchSize < Math.min(48, order.length) && Math.abs(beliefs[order[batchSize]]) >= Math.max(2.5, topAbs * 0.6)) batchSize += 6;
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
  let beliefs = beliefProp(P, grid, Math.min(budget, P.work + Math.min((budget - P.work) * 0.24, 125_000_000)), 260);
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
  const schedules = variant === 0 ? [[0.15, 15, 220, 0.5], [0.3, 8, 150, 0.5], [0.1, 20, 200, 0.35]] : variant === 1 ? [[0.3, 8, 150, 0.5], [0.08, 25, 220, 0.5], [0.22, 5, 180, 0.65]] : variant === 2 ? [[0.08, 25, 220, 0.5], [0.15, 15, 220, 0.5], [0.35, 4, 160, 0.4]] : variant === 3 ? [[0.2, 10, 200, 0.45], [0.12, 30, 240, 0.55], [0.28, 6, 170, 0.3]] : [[0.05, 35, 260, 0.6], [0.4, 3, 140, 0.25], [0.18, 12, 210, 0.5]];
  const bpVoters = [beliefs];
  let rBeliefs = beliefs, rE = plainEval.E;
  for (const [rf, rs, rr, rd] of schedules) {
    const rb = beliefProp(P, grid, Math.min(budget, P.work + Math.min((budget - P.work) * 0.11, 45_000_000)), rr, rf, rs, beliefs.msgs, rd);
    const re = roundedE(rb);
    if (P.verify(re.A)) return { grid: re.A, solved: true, work: P.work, P, bestU: 0, nodes: 0, E: 0 };
    bpVoters.push(rb);
    if (re.E < rE) { rE = re.E; rBeliefs = rb; }
  }
  const reinfBeliefs = bpVoters[1];
  const altBeliefs = bpVoters[2] ?? beliefs;
  const alt2Beliefs = bpVoters[3] ?? beliefs;
  ctx.beliefs = rBeliefs;
  {
    const sol = bpFix(rBeliefs, 5.0, 0.14);
    if (sol) return { grid: sol, solved: true, work: P.work, P, bestU: 0, nodes: ctx.nodes, E: 0 };
  }
  {
    ctx.beliefs = rBeliefs;
    const sol = cellDFSRestarts(P, grid, Math.min(budget, P.work + Math.min((budget - P.work) * 0.12, 35_000_000)), ctx);
    if (sol) return { grid: sol, solved: true, work: P.work, P, bestU: 0, nodes: ctx.nodes, E: 0 };
  }
  {
    const sol = bpDecimate(P, grid, Math.min(budget, P.work + Math.min((budget - P.work) * 0.16, 70_000_000)), ctx);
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
    ctx.guide = A; ctx.focus = focus; ctx.guideWeight = 1.2; ctx.beliefs = rBeliefs;
    let sol = dfs(P, baseGrid, Math.min(sliceBudget, P.work + (sliceBudget - P.work) * 0.55), ctx);
    if (!sol && P.work < sliceBudget) sol = cellDFSRestarts(P, baseGrid, sliceBudget, ctx);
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
        const keep = opts.filter(o => o[0] <= costs[li] + 1);
        const useOpts = keep.length >= 10 ? keep.slice(0, 24) : opts.slice(0, 16);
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
    for (let dmax = lb; dmax <= lb + 50; dmax += 1) {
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
    for (let widen = 0; widen < 5 && P.work < sliceBudget; widen++) {
      const belThresh = [1.5, 3, 5, 8, 12][widen];
      const slack = Math.min(widen, 4); // flip-cost slack over the line's current cost
      const g = grid.slice();
      const seeds = new Set();
      const focus = new Uint8Array(P.N);
      for (let i = 0; i < P.N; i++) {
        if (grid[i] !== 0) continue;
        const y = (i / P.W) | 0, x = i % P.W;
        const inViolated = costs[y] > 0 || costs[P.H + x] > 0;
        const free = inViolated
          || rowFlip[i] <= costs[y] + slack || colFlip[i] <= costs[P.H + x] + slack
          || Math.abs(rBeliefs[i]) < belThresh || (A[i] === 1) !== (rBeliefs[i] >= 0);
        if (free) { if (inViolated || Math.abs(rBeliefs[i]) < belThresh + 2) focus[i] = 1; }
        else { g[i] = A[i]; seeds.add(y); seeds.add(P.H + x); }
      }
      const pr = P.propagate(g, [...seeds], sliceBudget);
      if (pr !== 1) continue;
      if (P.unknowns(g) === 0) { if (P.verify(g)) return g; continue; }
      // belief-guided (not guide=A: A is exactly wrong on the violated lines)
      ctx.focus = focus; ctx.provenUnsat = false; ctx.cheapProbe = true;
      const wSlice = Math.min(sliceBudget, P.work + (sliceBudget - P.work) * (widen >= 3 ? 1 : 0.45));
      ctx.restart = 0;
      ctx.beliefs = rBeliefs;
      ctx.guide = A;
      let sol = cellDFSRestarts(P, g, Math.min(wSlice, P.work + (wSlice - P.work) * 0.45), ctx);
      ctx.guide = null;
      if (!sol && P.work < wSlice) sol = dfs(P, g, Math.min(wSlice, P.work + (wSlice - P.work) * 0.6), ctx);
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
      if (nd.depth >= 30) continue;
      A.set(A0);
      for (const i of nd.flips) A[i] = A[i] === 1 ? 2 : 1;
      // branch on the violated line with the fewest completions (most constrained)
      let bestLi = -1, bestCost = Infinity, bestComps = null;
      for (let li = 0; li < P.nLines; li++) {
        if (nd.costs[li] === 0) continue;
        const comps = lineCompletions(A, li, nd.costs[li] + 2, 40);
        if (comps.length && (!bestComps || comps.length < bestComps.length)) { bestComps = comps; bestLi = li; bestCost = nd.costs[li]; if (comps.length <= 2) break; }
      }
      if (bestLi < 0 || !bestComps) continue;
      // rank: fewer flips first, then flip low-confidence cells first
      bestComps.sort((a, b) => a.length - b.length || a.reduce((s, i) => s + Math.abs(rBeliefs[i]), 0) - b.reduce((s, i) => s + Math.abs(rBeliefs[i]), 0));
      bestComps = bestComps.slice(0, 20);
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
        else if (nE <= E0 + 6) {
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
  // A* completion search: state = flip set vs A0, g = Hamming distance,
  // h = max(ceil(E/2), max line cost) (each flip lowers E by at most 2 and
  // a line's cost by at most 1). Branch on the violated line with the fewest
  // completions; completions and line costs are cached.
  const astarComplete = (A0, sliceBudget) => {
    const costs0 = new Float64Array(P.nLines);
    let E0 = 0, mx0 = 0;
    for (let li = 0; li < P.nLines; li++) { costs0[li] = lineCostOf(P, A0, grid, li); E0 += costs0[li]; if (costs0[li] > mx0) mx0 = costs0[li]; }
    if (E0 === 0) return P.verify(A0) ? A0.slice() : null;
    rngState = 1357911;
    const z1 = new Uint32Array(P.N), z2 = new Uint32Array(P.N);
    for (let i = 0; i < P.N; i++) { z1[i] = (rnd() * 4294967296) >>> 0; z2[i] = (rnd() * 4294967296) >>> 0; }
    const compCache = new Map();
    const A = A0.slice();
    const getComps = (li, maxFlips) => {
      const L = li < P.H ? P.W : P.H;
      let h1 = 0, h2 = 0;
      for (let pp = 0; pp < L; pp++) { const gi = P.cellIndex(li, pp); const idx = pp * 3 + A[gi]; h1 ^= P.zc1[idx]; h2 ^= P.zc2[idx]; }
      const key = li + ':' + maxFlips + ':' + h1 + ':' + h2;
      let comps = compCache.get(key);
      if (comps) { P.work += 200; return comps; }
      comps = lineCompletions(A, li, maxFlips, 48);
      if (compCache.size > 200000) compCache.clear();
      compCache.set(key, comps);
      return comps;
    };
    const heap = [];
    const hpush = (nd) => { heap.push(nd); let i = heap.length - 1; while (i > 0) { const par = (i - 1) >> 1; const a = heap[par], b = heap[i]; if (a.f < b.f || (a.f === b.f && a.E <= b.E)) break; heap[par] = b; heap[i] = a; i = par; } };
    const hpop = () => { const top = heap[0]; const last = heap.pop(); if (heap.length) { heap[0] = last; let i = 0; for (;;) { const l = 2 * i + 1, r = l + 1; let m = i; const better = (x, y) => heap[x].f < heap[y].f || (heap[x].f === heap[y].f && heap[x].E < heap[y].E); if (l < heap.length && better(l, m)) m = l; if (r < heap.length && better(r, m)) m = r; if (m === i) break; const t = heap[m]; heap[m] = heap[i]; heap[i] = t; i = m; } } return top; };
    const seen = new Map();
    const h0 = Math.max(Math.ceil(E0 / 2), mx0);
    hpush({ f: h0, g: 0, E: E0, costs: costs0, flips: [], h1: 0, h2: 0 });
    seen.set('0:0', 0);
    let nodes = 0;
    while (heap.length && P.work < sliceBudget) {
      const nd = hpop();
      nodes++;
      A.set(A0);
      for (const i of nd.flips) A[i] = A[i] === 1 ? 2 : 1;
      if (nd.E === 0) { if (P.verify(A)) return A.slice(); continue; }
      // branch line: fewest completions among violated lines
      let bestLi = -1, bestComps = null;
      for (let li = 0; li < P.nLines; li++) {
        if (nd.costs[li] === 0) continue;
        const comps = getComps(li, nd.costs[li] + 2);
        if (comps.length && (!bestComps || comps.length < bestComps.length)) { bestComps = comps; bestLi = li; if (comps.length <= 2) break; }
      }
      if (bestLi < 0 || !bestComps) continue;
      const comps = bestComps.slice().sort((a, b) => a.length - b.length || a.reduce((sm, i) => sm + Math.abs(rBeliefs[i]), 0) - b.reduce((sm, i) => sm + Math.abs(rBeliefs[i]), 0)).slice(0, 24);
      for (const comp of comps) {
        if (P.work > sliceBudget) break;
        if (comp.length === 0) continue;
        const affected = new Set([bestLi]);
        for (const i of comp) affected.add(bestLi < P.H ? P.H + (i % P.W) : (i / P.W) | 0);
        for (const i of comp) A[i] = A[i] === 1 ? 2 : 1;
        const ncosts = nd.costs.slice();
        let nE = nd.E, nMx = 0;
        for (const li of affected) { const c = lineCostOf(P, A, grid, li); nE += c - ncosts[li]; ncosts[li] = c; }
        for (let li = 0; li < P.nLines; li++) if (ncosts[li] > nMx) nMx = ncosts[li];
        let h1 = nd.h1, h2 = nd.h2;
        const flipSet = new Set(nd.flips);
        for (const i of comp) { h1 ^= z1[i]; h2 ^= z2[i]; if (flipSet.has(i)) flipSet.delete(i); else flipSet.add(i); }
        if (nE === 0) { if (P.verify(A)) return A.slice(); }
        const g2 = flipSet.size;
        const key = h1 + ':' + h2;
        const prev = seen.get(key);
        if (prev === undefined || g2 < prev) {
          seen.set(key, g2);
          const hh = Math.max(Math.ceil(nE / 2), nMx);
          hpush({ f: g2 + hh, g: g2, E: nE, costs: ncosts, flips: [...flipSet], h1, h2 });
        }
        for (const i of comp) A[i] = A[i] === 1 ? 2 : 1;
      }
      if (heap.length > 70000) {
        heap.sort((a, b) => a.f - b.f || a.E - b.E);
        heap.length = 35000;
        for (let i = (heap.length >> 1) - 1; i >= 0; i--) { let j = i; for (;;) { const l = 2 * j + 1, r = l + 1; let m = j; const better = (x, y) => heap[x].f < heap[y].f || (heap[x].f === heap[y].f && heap[x].E < heap[y].E); if (l < heap.length && better(l, m)) m = l; if (r < heap.length && better(r, m)) m = r; if (m === j) break; const t = heap[m]; heap[m] = heap[j]; heap[j] = t; j = m; } }
      }
    }
    return null;
  };
  // Component repair: fix consensus cells (BP voters + LS bests agree),
  // propagate, then exact-solve the unknown components smallest-first with
  // probing; on a proven-unsat component, unfix its lowest-belief fixed
  // cells and retry. Localized learning unlike global LNS.
  const componentRepair = (A, sliceBudget) => {
    const fixedVal = new Int8Array(P.N);
    for (let i = 0; i < P.N; i++) {
      if (grid[i] !== 0) continue;
      let score = 0, minAbs = Infinity;
      for (const bv of bpVoters) { score += bv[i] >= 0 ? 1 : -1; minAbs = Math.min(minAbs, Math.abs(bv[i])); }
      for (const lb of lsBests) score += lb.grid[i] === 1 ? 1 : -1;
      const need = bpVoters.length + lsBests.length - 1;
      if (Math.abs(score) >= need && minAbs >= 1.2 && (A[i] === 1) === (score > 0)) fixedVal[i] = A[i];
    }
    const free = new Uint8Array(P.N);
    const belOf = (i) => Math.min(Math.abs(beliefs[i]), Math.abs(reinfBeliefs[i]));
    for (let iter = 0; iter < 30 && P.work < sliceBudget; iter++) {
      const g = grid.slice();
      const seeds = new Set();
      const prov = new Int32Array(P.N);
      for (let i = 0; i < P.N; i++) {
        if (g[i] !== 0) { prov[i] = -2; continue; }
        if (fixedVal[i] !== 0 && !free[i]) { g[i] = fixedVal[i]; prov[i] = -3; seeds.add((i / P.W) | 0); seeds.add(P.H + (i % P.W)); }
      }
      P.prov = prov;
      const pr = P.propagate(g, [...seeds], sliceBudget);
      P.prov = null;
      if (pr === 0) {
        const bl = P.badLine;
        const conflictLines = new Set([bl]);
        const L = bl < P.H ? P.W : P.H;
        for (let pp = 0; pp < L; pp++) { const gi = P.cellIndex(bl, pp); if (prov[gi] >= 0) conflictLines.add(prov[gi]); }
        const cand = [];
        for (const li of conflictLines) {
          const LL = li < P.H ? P.W : P.H;
          for (let pp = 0; pp < LL; pp++) { const gi = P.cellIndex(li, pp); if (prov[gi] === -3 && !free[gi]) cand.push([belOf(gi), gi]); }
        }
        cand.sort((a, b) => a[0] - b[0]);
        if (!cand.length) return null;
        for (let t = 0; t < Math.min(24, cand.length); t++) free[cand[t][1]] = 1;
        continue;
      }
      if (pr !== 1) return null;
      if (P.unknowns(g) === 0) return P.verify(g) ? g : null;
      const comps = allComponents(P, g).sort((a, b) => a.cells.length - b.cells.length);
      let progress = false;
      for (const comp of comps) {
        if (P.work >= sliceBudget) break;
        const focus = new Uint8Array(P.N);
        for (const c of comp.cells) focus[c] = 1;
        const ngBefore = ctx.nogoods ? ctx.nogoods.length : 0;
        if (ctx.deadSet && ctx.z1) { let ha = 0, hb = 0; for (let i = 0; i < P.N; i++) { if (g[i] === 1) ha ^= ctx.z1[i]; else if (g[i] === 2) hb ^= ctx.z2[i]; } ctx.deadSet.delete(ha + ':' + hb); }
        ctx.focus = focus; ctx.guide = A; ctx.guideWeight = 0.8; ctx.beliefs = rBeliefs; ctx.provenUnsat = false; ctx.noProbe = true;
        let sol = cellDFSRestarts(P, g, Math.min(sliceBudget, P.work + Math.max(8_000_000, (sliceBudget - P.work) * 0.45)), ctx);
        if (!sol && P.work < sliceBudget && !ctx.provenUnsat) sol = cellDFS(P, g, Math.min(sliceBudget, P.work + Math.max(8_000_000, (sliceBudget - P.work) * 0.5)), ctx, 80000);
        ctx.noProbe = false;
        if (!sol && P.work < sliceBudget && !ctx.provenUnsat) sol = dfs(P, g, Math.min(sliceBudget, P.work + Math.max(6_000_000, (sliceBudget - P.work) * 0.3)), ctx);
        ctx.focus = null; ctx.guide = null; ctx.guideWeight = 0.4;
        if (sol) return sol;
        if (ctx.provenUnsat) {
          // guilty fixed cells: find a focus cell whose both values
          // contradict under propagation; the fixed cells in both
          // contradiction cones (provenance BFS from the bad lines)
          // cannot all hold.
          const guilty = new Set();
          const guiltyScore = new Map();
          {
            const candCells = comp.cells.slice().sort((a, b) => belOf(a) - belOf(b)).slice(0, 160);
            const coneOf = (tg, tprov, ngProv, badLine) => {
              const out = new Map();
              const seen = new Uint8Array(P.N);
              let queue = [];
              if (badLine <= -2 && ctx.nogoods) {
                for (const [nc] of ctx.nogoods[-badLine - 2]) if (tg[nc]) queue.push(nc);
              } else {
                const LL = badLine < P.H ? P.W : P.H;
                for (let pp = 0; pp < LL; pp++) { const gi = P.cellIndex(badLine, pp); if (tg[gi]) queue.push(gi); }
              }
              for (let depth = 0; queue.length && depth < 12; depth++) {
                const next = [];
                for (const c of queue) {
                  if (seen[c]) continue; seen[c] = 1;
                  if (tprov[c] === -3) out.set(c, 1 / (1 + depth));
                  else if (tprov[c] >= 0) {
                    const li = tprov[c];
                    const L2 = li < P.H ? P.W : P.H;
                    for (let pp = 0; pp < L2; pp++) { const gi = P.cellIndex(li, pp); if (tg[gi] && !seen[gi]) next.push(gi); }
                  } else if (tprov[c] === -4 && ngProv[c] >= 0 && ctx.nogoods) {
                    for (const [nc] of ctx.nogoods[ngProv[c]]) if (tg[nc] && !seen[nc]) next.push(nc);
                  }
                }
                queue = next;
              }
              return out;
            };
            const trialPropagate = (tg, tprov, ngProv, seedLines) => {
              let dirty = seedLines;
              for (let round = 0; round < 40; round++) {
                P.prov = tprov;
                const pr = P.propagate(tg, dirty, sliceBudget);
                P.prov = null;
                if (pr !== 1) return P.badLine;
                dirty = [];
                if (ctx.nogoods) for (let ni = 0; ni < ctx.nogoods.length; ni++) {
                  const ng = ctx.nogoods[ni];
                  let un = 0, unCell = -1, unVal = 0, dead = false;
                  for (const [c, v] of ng) {
                    if (tg[c] === 0) { un++; unCell = c; unVal = v; if (un > 1) break; }
                    else if (tg[c] !== v) { dead = true; break; }
                  }
                  if (!dead && un === 0) return -(ni + 2);
                  if (!dead && un === 1) {
                    tg[unCell] = unVal === 1 ? 2 : 1;
                    tprov[unCell] = -4; ngProv[unCell] = ni;
                    dirty.push((unCell / P.W) | 0, P.H + (unCell % P.W));
                  }
                }
                if (!dirty.length) return -1;
              }
              return -1;
            };
            for (const c of candCells) {
              if (P.work > compEnd) break;
              for (const v of [1, 2]) {
                const tg = g.slice();
                const tprov = Int32Array.from(prov);
                const ngProv = new Int32Array(P.N).fill(-1);
                tg[c] = v; tprov[c] = -1;
                const bl = trialPropagate(tg, tprov, ngProv, [ (c / P.W) | 0, P.H + (c % P.W) ]);
                if (bl === -1) continue;
                for (const [gi, w] of coneOf(tg, tprov, ngProv, bl)) if (!free[gi]) guiltyScore.set(gi, (guiltyScore.get(gi) || 0) + w);
              }
            }
            for (const [gi, sc] of guiltyScore) if (sc >= 1.5) guilty.add(gi);
            if (!guilty.size) for (const [gi] of guiltyScore) guilty.add(gi);
          }
          if (!guilty.size && ctx.nogoods) for (const ng of ctx.nogoods) {
            let unmatched = 0, unmatchedUnknown = true;
            for (const [c, v] of ng) if (g[c] !== v) { unmatched++; if (g[c] !== 0) unmatchedUnknown = false; }
            if (unmatched <= 1 && unmatchedUnknown) for (const [c] of ng) if (prov[c] === -3 && !free[c]) guilty.add(c);
          }
          const candSet = new Set(guilty);
          for (let hop = 0; hop < 2; hop++) {
            const frontier = [...candSet];
            for (const gi of frontier) {
              const y = (gi / P.W) | 0, x = gi % P.W;
              for (let pp = 0; pp < P.W; pp++) { const cc = y * P.W + pp; if (prov[cc] === -3 && !free[cc]) candSet.add(cc); }
              for (let pp = 0; pp < P.H; pp++) { const cc = pp * P.W + x; if (prov[cc] === -3 && !free[cc]) candSet.add(cc); }
            }
          }
          let cand = [...candSet].map(gi => [-(guiltyScore.get(gi) || 0), belOf(gi), gi]);
          if (!cand.length) {
            for (const li of comp.lines) {
              const LL = li < P.H ? P.W : P.H;
              for (let pp = 0; pp < LL; pp++) { const gi = P.cellIndex(li, pp); if (prov[gi] === -3 && !free[gi]) cand.push([0, belOf(gi), gi]); }
            }
          }
          cand.sort((a, b) => a[0] - b[0] || a[1] - b[1]);
          if (!cand.length) return null;
          if (guilty.size) { for (let t = 0; t < Math.min(350, cand.length); t++) free[cand[t][2]] = 1; }
          else for (let t = 0; t < Math.min(90, cand.length); t++) free[cand[t][2]] = 1;
          progress = true;
          break;
        }
        // component not finished within slice: move to next component
      }
      if (!progress) {
        const cand = [];
        for (let i = 0; i < P.N; i++) if (prov[i] === -3 && !free[i]) cand.push([belOf(i), i]);
        cand.sort((a, b) => a[0] - b[0]);
        if (!cand.length) return null;
        for (let t = 0; t < Math.min(16, cand.length); t++) free[cand[t][1]] = 1;
      }
    }
    return null;
  };
  // BP pinning search: pin candidate cells (in violated lines of the
  // rounded BP assignment) to the opposite value, refresh BP warm-started,
  // and keep pins that lower the rounded energy. Flips BP domain walls that
  // plain LS cannot traverse.
  const wallRepair = (A, sliceBudget) => {
    const costs = new Float64Array(P.nLines);
    for (let li = 0; li < P.nLines; li++) costs[li] = lineCostOf(P, A, grid, li);
    const vRows = [], vCols = [];
    for (let y = 0; y < P.H; y++) if (costs[y] > 0) vRows.push(y);
    for (let x = 0; x < P.W; x++) if (costs[P.H + x] > 0) vCols.push(x);
    if (!vRows.length && !vCols.length) return P.verify(A) ? A.slice() : null;
    const tryRegion = (free, iterBudget) => {
      const g = grid.slice();
      const seeds = new Set();
      const focus = new Uint8Array(P.N);
      for (let i = 0; i < P.N; i++) {
        if (grid[i] !== 0) continue;
        if (free[i]) focus[i] = 1;
        else { g[i] = A[i]; seeds.add((i / P.W) | 0); seeds.add(P.H + (i % P.W)); }
      }
      const pr = P.propagate(g, [...seeds], iterBudget);
      if (pr !== 1) return null;
      if (P.unknowns(g) === 0) return P.verify(g) ? g : null;
      ctx.focus = focus; ctx.guide = A; ctx.beliefs = rBeliefs; ctx.provenUnsat = false; ctx.guideWeight = 0.85;
      let sol = cellDFSRestarts(P, g, Math.min(iterBudget, P.work + (iterBudget - P.work) * 0.5), ctx);
      if (!sol && P.work < iterBudget && !ctx.provenUnsat) sol = dfs(P, g, Math.min(iterBudget, P.work + (iterBudget - P.work) * 0.55), ctx);
      if (!sol && P.work < iterBudget && !ctx.provenUnsat) sol = cellDFS(P, g, iterBudget, ctx, 300000);
      ctx.focus = null; ctx.guide = null; ctx.guideWeight = 0.4;
      return sol;
    };
    // disagreement region: BP voters split or weak belief, dilated
    {
      const free = new Uint8Array(P.N);
      for (let i = 0; i < P.N; i++) {
        if (grid[i] !== 0) continue;
        let pos = 0, neg = 0;
        for (const bv of bpVoters) { if (bv[i] >= 0) pos++; else neg++; }
        const y = (i / P.W) | 0, x = i % P.W;
        if ((pos && neg) || Math.abs(rBeliefs[i]) < 3 || costs[y] > 0 || costs[P.H + x] > 0) free[i] = 1;
      }
      const dil = free.slice();
      for (let i = 0; i < P.N; i++) if (free[i]) {
        const y = (i / P.W) | 0, x = i % P.W;
        for (let dy = -2; dy <= 2; dy++) for (let dx = -2; dx <= 2; dx++) {
          const yy = y + dy, xx = x + dx;
          if (yy >= 0 && yy < P.H && xx >= 0 && xx < P.W) dil[yy * P.W + xx] = 1;
        }
      }
      const iterBudget = Math.min(sliceBudget, P.work + Math.max(15_000_000, (sliceBudget - P.work) * 0.4));
      const sol = tryRegion(dil, iterBudget);
      if (sol) return sol;
    }
    // widening full bands around violated lines; widen again on proven-unsat
    for (let d = 14; d <= 46 && P.work < sliceBudget; d += 8) {
      const free = new Uint8Array(P.N);
      for (let i = 0; i < P.N; i++) {
        if (grid[i] !== 0) continue;
        const y = (i / P.W) | 0, x = i % P.W;
        let f = costs[y] > 0 || costs[P.H + x] > 0 || Math.abs(rBeliefs[i]) < 3;
        if (!f) for (const vy of vRows) if (Math.abs(y - vy) <= d) { f = true; break; }
        if (!f) for (const vx of vCols) if (Math.abs(x - vx) <= d) { f = true; break; }
        if (f) free[i] = 1;
      }
      const iterBudget = Math.min(sliceBudget, P.work + Math.max(12_000_000, (sliceBudget - P.work) * 0.55));
      const sol = tryRegion(free, iterBudget);
      if (sol) return sol;
    }
    return null;
  };
  const bpPinSearch = (sliceBudget) => {
    let cur = grid.slice();
    let curBel = rBeliefs;
    let curE = rE;
    const pinned = new Uint8Array(P.N);
    const roundA = (bel, g) => {
      const A = new Int8Array(P.N);
      for (let i = 0; i < P.N; i++) A[i] = g[i] !== 0 ? g[i] : (bel[i] >= 0 ? 1 : 2);
      let E = 0;
      for (let li = 0; li < P.nLines; li++) E += lineCostOf(P, A, g, li);
      return { A, E };
    };
    for (let iter = 0; iter < 26 && P.work < sliceBudget; iter++) {
      const { A, E } = roundA(curBel, cur);
      if (E === 0 && P.verify(A)) return A;
      curE = E;
      const costs = new Float64Array(P.nLines);
      for (let li = 0; li < P.nLines; li++) costs[li] = lineCostOf(P, A, cur, li);
      const cand = [];
      for (let i = 0; i < P.N; i++) {
        if (cur[i] !== 0 || pinned[i]) continue;
        const y = (i / P.W) | 0, x = i % P.W;
        if (costs[y] > 0 || costs[P.H + x] > 0) cand.push([Math.abs(curBel[i]), i]);
      }
      if (!cand.length) break;
      cand.sort((a, b) => a[0] - b[0] || a[1] - b[1]);
      let best = null;
      for (const [, cell] of cand.slice(0, 6)) {
        if (P.work >= sliceBudget) break;
        const g2 = cur.slice();
        g2[cell] = A[cell] === 1 ? 2 : 1;
        const pr = P.propagate(g2, [(cell / P.W) | 0, P.H + (cell % P.W)], sliceBudget);
        if (pr !== 1) continue;
        if (P.unknowns(g2) === 0) { if (P.verify(g2)) return g2; continue; }
        const bel2 = beliefProp(P, g2, Math.min(sliceBudget, P.work + 6_000_000), 15, 0.12, 5, curBel.msgs);
        const r2 = roundA(bel2, g2);
        if (r2.E === 0 && P.verify(r2.A)) return r2.A;
        if (!best || r2.E < best.E) best = { E: r2.E, g: g2, bel: bel2, cell };
      }
      if (!best) break;
      if (best.E <= curE + 6) {
        const improved = best.E < curE;
        cur = best.g; curBel = best.bel; pinned[best.cell] = 1;
        if (improved || iter % 3 === 2) {
          const ls = localSearch(P, cur, curBel, Math.min(sliceBudget, P.work + Math.min((sliceBudget - P.work) * 0.22, 22_000_000)), 606060 + iter * 131, 1);
          if (ls.E === 0 && P.verify(ls.grid)) return ls.grid;
          if (ls.E <= 8) {
            const rr = regionRepair(ls.grid.slice(), Math.min(sliceBudget, P.work + Math.min((sliceBudget - P.work) * 0.3, 30_000_000)));
            if (rr) return rr;
            const fd = flipDFS(ls.grid.slice(), Math.min(sliceBudget, P.work + Math.min((sliceBudget - P.work) * 0.2, 18_000_000)));
            if (fd) return fd;
          }
        }
      } else break;
    }
    return null;
  };
  // Region repair / LNS: free a spatial region (bands around violated lines,
  // then random blocks near violated cells), fix everything else to A, and
  // exact-search the region with guide=A. Widening bands first; random blocks
  // after. Strong when the BP/LS error is a localized domain wall.
  const regionRepair = (A, sliceBudget) => {
    const costs = new Float64Array(P.nLines);
    for (let li = 0; li < P.nLines; li++) costs[li] = lineCostOf(P, A, grid, li);
    const vRows = [], vCols = [];
    for (let y = 0; y < P.H; y++) if (costs[y] > 0) vRows.push(y);
    for (let x = 0; x < P.W; x++) if (costs[P.H + x] > 0) vCols.push(x);
    if (!vRows.length && !vCols.length) return P.verify(A) ? A.slice() : null;
    const tryRegion = (free, iterBudget) => {
      const g = grid.slice();
      const seeds = new Set();
      const focus = new Uint8Array(P.N);
      for (let i = 0; i < P.N; i++) {
        if (grid[i] !== 0) continue;
        if (free[i]) { const y = (i / P.W) | 0, x = i % P.W; if (costs[y] > 0 || costs[P.H + x] > 0 || Math.abs(rBeliefs[i]) < 6) focus[i] = 1; }
        else { g[i] = A[i]; seeds.add((i / P.W) | 0); seeds.add(P.H + (i % P.W)); }
      }
      const pr = P.propagate(g, [...seeds], iterBudget);
      if (pr !== 1) return null;
      if (P.unknowns(g) === 0) return P.verify(g) ? g : null;
      const prb = probe(P, g, Math.min(iterBudget, P.work + 3_000_000), ctx.impacts, 80, 30, focus);
      if (prb === 0) return null;
      if (P.unknowns(g) === 0) return P.verify(g) ? g : null;
      ctx.focus = focus; ctx.guide = A; ctx.beliefs = rBeliefs; ctx.provenUnsat = false;
      ctx.guideWeight = 0.8;
      let sol = dfs(P, g, Math.min(iterBudget, P.work + (iterBudget - P.work) * 0.55), ctx);
      ctx.guideWeight = 0.4;
      if (!sol && P.work < iterBudget) sol = cellDFSRestarts(P, g, iterBudget, ctx);
      ctx.focus = null; ctx.guide = null;
      return sol;
    };
    // rectangles at violated row/col intersections (domain-wall sites)
    const centers = [];
    for (const vy of vRows) for (const vx of vCols) centers.push([vy, vx]);
    if (!centers.length) for (const vy of vRows) centers.push([vy, (P.W / 2) | 0]);
    if (!centers.length) for (const vx of vCols) centers.push([(P.H / 2) | 0, vx]);
    for (const [cy, cx] of centers.slice(0, 2)) {
      for (const d of [11, 17, 24]) {
        if (P.work >= sliceBudget) return null;
        const free = new Uint8Array(P.N);
        for (let i = 0; i < P.N; i++) {
          if (grid[i] !== 0) continue;
          const y = (i / P.W) | 0, x = i % P.W;
          if ((Math.abs(y - cy) <= d && Math.abs(x - cx) <= d) || costs[y] > 0 || costs[P.H + x] > 0) free[i] = 1;
        }
        const iterBudget = Math.min(sliceBudget, P.work + Math.max(10_000_000, (sliceBudget - P.work) * 0.35));
        const sol = tryRegion(free, iterBudget);
        if (sol) return sol;
      }
    }
    // widening bands around violated lines
    for (const d of [5, 9, 14, 20, 28]) {
      if (P.work >= sliceBudget) return null;
      const free = new Uint8Array(P.N);
      for (let i = 0; i < P.N; i++) {
        if (grid[i] !== 0) continue;
        const y = (i / P.W) | 0, x = i % P.W;
        let f = costs[y] > 0 || costs[P.H + x] > 0 || Math.abs(rBeliefs[i]) < 2.5;
        if (!f) for (const vy of vRows) if (Math.abs(y - vy) <= d) { f = true; break; }
        if (!f) for (const vx of vCols) if (Math.abs(x - vx) <= d) { f = true; break; }
        if (f) free[i] = 1;
      }
      const iterBudget = Math.min(sliceBudget, P.work + Math.max(8_000_000, (sliceBudget - P.work) * 0.3));
      const sol = tryRegion(free, iterBudget);
      if (sol) return sol;
    }
    // random blocks near violated cells
    rngState = 98712345 + variant * 31337;
    const vCells = [];
    for (let i = 0; i < P.N; i++) { const y = (i / P.W) | 0, x = i % P.W; if (grid[i] === 0 && (costs[y] > 0 || costs[P.H + x] > 0)) vCells.push(i); }
    for (let iter = 0; iter < 60 && P.work < sliceBudget; iter++) {
      const c = vCells.length ? vCells[(rnd() * vCells.length) | 0] : (rnd() * P.N) | 0;
      const cy = (c / P.W) | 0, cx = c % P.W;
      const hh = 9 + ((rnd() * 14) | 0), hw = 9 + ((rnd() * 14) | 0);
      const y0 = Math.max(0, cy - hh + ((rnd() * 8) | 0)), x0 = Math.max(0, cx - hw + ((rnd() * 8) | 0));
      const y1 = Math.min(P.H - 1, y0 + 2 * hh), x1 = Math.min(P.W - 1, x0 + 2 * hw);
      const free = new Uint8Array(P.N);
      for (let i = 0; i < P.N; i++) {
        if (grid[i] !== 0) continue;
        const y = (i / P.W) | 0, x = i % P.W;
        if ((y >= y0 && y <= y1 && x >= x0 && x <= x1) || costs[y] > 0 || costs[P.H + x] > 0) free[i] = 1;
      }
      const iterBudget = Math.min(sliceBudget, P.work + Math.max(8_000_000, (sliceBudget - P.work) * 0.25));
      const sol = tryRegion(free, iterBudget);
      if (sol) return sol;
    }
    return null;
  };
  // Depth-first flip search: branch on completions of the most constrained
  // violated line, children ordered by resulting E, iterative deepening on
  // total flips, transposition on flip-set hash. Dives to deep solutions
  // that best-first/A* plateau search misses.
  const flipDFS = (A0, sliceBudget) => {
    const costs0 = new Float64Array(P.nLines);
    let E0 = 0;
    for (let li = 0; li < P.nLines; li++) { costs0[li] = lineCostOf(P, A0, grid, li); E0 += costs0[li]; }
    if (E0 === 0) return P.verify(A0) ? A0.slice() : null;
    rngState = 24681357;
    const z1 = new Uint32Array(P.N), z2 = new Uint32Array(P.N);
    for (let i = 0; i < P.N; i++) { z1[i] = (rnd() * 4294967296) >>> 0; z2[i] = (rnd() * 4294967296) >>> 0; }
    const compCache = new Map();
    const A = A0.slice();
    const flipped = new Uint8Array(P.N);
    const getComps = (li, maxFlips) => {
      const L = li < P.H ? P.W : P.H;
      let h1 = 0, h2 = 0;
      for (let pp = 0; pp < L; pp++) { const gi = P.cellIndex(li, pp); const idx = pp * 3 + A[gi]; h1 ^= P.zc1[idx]; h2 ^= P.zc2[idx]; }
      const key = li + ':' + maxFlips + ':' + h1 + ':' + h2;
      let comps = compCache.get(key);
      if (comps) { P.work += 200; return comps; }
      comps = lineCompletions(A, li, maxFlips, 200);
      if (compCache.size > 200000) compCache.clear();
      compCache.set(key, comps);
      return comps;
    };
    const seen = new Map();
    let found = null;
    const dfsF = (costsIn, E, flipCount, h1, h2, cap, depth) => {
      if (found) return true;
      if (P.work > sliceBudget || depth > 90) return false;
      if (E === 0) { if (P.verify(A)) { found = A.slice(); return true; } return false; }
      if (flipCount >= cap) return false;
      const key = h1 + ':' + h2;
      const prev = seen.get(key);
      if (prev !== undefined && prev <= flipCount) return false;
      seen.set(key, flipCount);
      // forced-flip propagation: cells flipped in every completion of a
      // violated line (within cost+3 flips) are flipped in all near
      // solutions; apply them before branching.
      const costs = costsIn.slice();
      const appliedForced = [];
      for (let fiter = 0; fiter < 5; fiter++) {
        let changed = false;
        for (let li = 0; li < P.nLines; li++) {
          if (costs[li] === 0) continue;
          const comps = getComps(li, costs[li] + 5);
          if (!comps.length) { for (const i of appliedForced) { A[i] = A[i] === 1 ? 2 : 1; flipped[i] ^= 1; } return false; }
          const inter = new Set(comps[0]);
          for (let ci = 1; ci < comps.length && inter.size; ci++) { const cs = new Set(comps[ci]); for (const i of inter) if (!cs.has(i)) inter.delete(i); }
          if (!inter.size) continue;
          const affected = new Set([li]);
          for (const i of inter) { A[i] = A[i] === 1 ? 2 : 1; flipped[i] ^= 1; appliedForced.push(i); h1 ^= z1[i]; h2 ^= z2[i]; flipCount += flipped[i] ? 1 : -1; affected.add(li < P.H ? P.H + (i % P.W) : (i / P.W) | 0); }
          for (const ali of affected) { const c = lineCostOf(P, A, grid, ali); E += c - costs[ali]; costs[ali] = c; }
          changed = true;
          if (E === 0) { if (P.verify(A)) { found = A.slice(); return true; } }
          if (flipCount > cap || P.work > sliceBudget) { for (const i of appliedForced) { A[i] = A[i] === 1 ? 2 : 1; flipped[i] ^= 1; } return false; }
          break;
        }
        if (!changed) break;
      }
      const undoForced = () => { for (const i of appliedForced) { A[i] = A[i] === 1 ? 2 : 1; flipped[i] ^= 1; } };
      // branch line: fewest completions among violated lines
      let bestLi = -1, bestComps = null;
      for (let li = 0; li < P.nLines; li++) {
        if (costs[li] === 0) continue;
        const comps = getComps(li, costs[li] + 5);
        if (comps.length && (!bestComps || comps.length < bestComps.length)) { bestComps = comps; bestLi = li; if (comps.length <= 2) break; }
      }
      if (bestLi < 0 || !bestComps) { undoForced(); return false; }
      // prefilter completions by (flips, belief mass), then exact-order by nE
      const pre = bestComps.filter(c => c.length > 0).sort((a, b) => a.length - b.length).slice(0, 48);
      const children = [];
      for (const comp of pre) {
        const affected = new Set([bestLi]);
        for (const i of comp) affected.add(bestLi < P.H ? P.H + (i % P.W) : (i / P.W) | 0);
        for (const i of comp) A[i] = A[i] === 1 ? 2 : 1;
        let nE = E;
        const nc = new Map();
        for (const li of affected) { const c = lineCostOf(P, A, grid, li); nc.set(li, c); nE += c - costs[li]; }
        for (const i of comp) A[i] = A[i] === 1 ? 2 : 1;
        if (nE <= E0 + 10) children.push([nE, comp, nc]);
      }
      children.sort((a, b) => a[0] - b[0] || a[1].length - b[1].length);
      for (const [nE, comp, nc] of children) {
        let nh1 = h1, nh2 = h2, nFlip = flipCount;
        for (const i of comp) { nh1 ^= z1[i]; nh2 ^= z2[i]; nFlip += flipped[i] ? -1 : 1; }
        if (nFlip > cap) continue;
        for (const i of comp) { A[i] = A[i] === 1 ? 2 : 1; flipped[i] ^= 1; }
        const saved = [];
        for (const [li, c] of nc) { saved.push([li, costs[li]]); costs[li] = c; }
        if (dfsF(costs, nE, nFlip, nh1, nh2, cap, depth + 1)) return true;
        for (const [li, c] of saved) costs[li] = c;
        for (const i of comp) { A[i] = A[i] === 1 ? 2 : 1; flipped[i] ^= 1; }
        if (P.work > sliceBudget) { undoForced(); return false; }
      }
      undoForced();
      return false;
    };
    for (const cap of [24, 40, 64, 96, 140, 200]) {
      seen.clear();
      A.set(A0); flipped.fill(0);
      const costs = costs0.slice();
      if (dfsF(costs, E0, 0, 0, 0, cap, 0)) return found;
      if (P.work > sliceBudget) return null;
    }
    return null;
  };
  let lsBest = null;
  const lsBests = [];
  const lsRound = (seed, lsFrac, bel = rBeliefs, tempScale = 1, phaseBudget = budget) => {
    const ls = localSearch(P, grid, bel, Math.min(phaseBudget, P.work + (phaseBudget - P.work) * lsFrac), seed + variant * 1000003, tempScale);
    if (ls.E === 0 && P.verify(ls.grid)) return ls.grid;
    lsBests.push(ls);
    if (!lsBest || ls.E < lsBest.E) lsBest = ls;
    let A2 = ls.grid;
    if (ls.E <= 24) {
      A2 = ls.grid.slice();
      const pf = pairFlip(A2, Math.min(phaseBudget, P.work + Math.min((phaseBudget - P.work) * 0.05, 8_000_000)));
      if (pf) return pf;
      const fd = flipDFS(A2, Math.min(phaseBudget, P.work + Math.min((phaseBudget - P.work) * 0.25, ls.E <= 10 ? 35_000_000 : 22_000_000)));
      if (fd) return fd;
      const rd = repairDFS(A2, Math.min(phaseBudget, P.work + Math.min((phaseBudget - P.work) * 0.4, ls.E <= 10 ? 75_000_000 : 45_000_000)));
      if (rd) return rd;
      const rr = regionRepair(A2, Math.min(phaseBudget, P.work + Math.min((phaseBudget - P.work) * 0.4, ls.E <= 10 ? 75_000_000 : 45_000_000)));
      if (rr) return rr;
      const ac = astarComplete(A2, Math.min(phaseBudget, P.work + Math.min((phaseBudget - P.work) * 0.15, 18_000_000)));
      if (ac) return ac;
      const cs = completionSearch(A2, Math.min(phaseBudget, P.work + Math.min((phaseBudget - P.work) * 0.12, 12_000_000)));
      if (cs) return cs;
      const fs = flipSearch(A2, Math.min(phaseBudget, P.work + Math.min((phaseBudget - P.work) * 0.12, 12_000_000)));
      if (fs) return fs;
      }
    return null;
  };
  // Phase milestones: guaranteed slices for each closer family, computed
  // from the budget remaining after the BP phases.
  const rem0 = budget - P.work;
  const ms = (f) => Math.min(budget, P.work + rem0 * f);
  const ls1End = ms(0.26), regionEnd = ms(0.32), compEnd = ms(0.50), wallEnd = ms(0.68), dfsEnd = ms(0.75), pinEnd = ms(0.79), focusEnd = ms(0.82), lcEnd = ms(0.87), ls2End = ms(0.91);
  {
    const s1 = lsRound(424242, 0.30, rBeliefs, 1, ls1End);
    if (s1) return { grid: s1, solved: true, work: P.work, P, bestU: 0, nodes: ctx.nodes, E: 0 };
  }
  if (P.work < budget && lsBest && lsBest.E <= 8) {
    const fdE = flipDFS(lsBest.grid.slice(), Math.min(regionEnd, P.work + 80_000_000));
    if (fdE) return { grid: fdE, solved: true, work: P.work, P, bestU: 0, nodes: ctx.nodes, E: 0 };
  }
  if (P.work < budget && lsBest && lsBest.E <= 24) {
    const rr = regionRepair(lsBest.grid.slice(), regionEnd);
    if (rr) return { grid: rr, solved: true, work: P.work, P, bestU: 0, nodes: ctx.nodes, E: 0 };
  }
  if (P.work < budget && lsBest && lsBest.E <= 24) {
    const cr = componentRepair(lsBest.grid.slice(), compEnd);
    if (cr) return { grid: cr, solved: true, work: P.work, P, bestU: 0, nodes: ctx.nodes, E: 0 };
  }
  if (P.work < budget && lsBest && lsBest.E <= 24) {
    const wr = wallRepair(lsBest.grid.slice(), wallEnd);
    if (wr) return { grid: wr, solved: true, work: P.work, P, bestU: 0, nodes: ctx.nodes, E: 0 };
  }
  if (P.work < budget && lsBest && lsBest.E <= 24) {
    // Wall flip: branch on BP-disagreement + violated-line cells with the
    // guide flipped on disagreement cells (the LS basin is wrong exactly
    // there; following it leads to dead ends).
    const A = lsBest.grid;
    const focus = new Uint8Array(P.N);
    const guide2 = A.slice();
    let nDis = 0;
    for (let i = 0; i < P.N; i++) {
      if (grid[i] !== 0) continue;
      let pos = 0, neg = 0;
      for (const bv of bpVoters) { if (bv[i] >= 0) pos++; else neg++; }
      const y = (i / P.W) | 0, x = i % P.W;
      const dis = pos && neg;
      if (dis || Math.abs(rBeliefs[i]) < 2.5) { guide2[i] = A[i] === 1 ? 2 : 1; nDis++; }
      if (dis || Math.abs(rBeliefs[i]) < 1.5 || lineCostOf(P, A, grid, y) > 0 || lineCostOf(P, A, grid, P.H + x) > 0) focus[i] = 1;
    }
    if (nDis > 0) {
      ctx.focus = focus; ctx.guide = guide2; ctx.beliefs = rBeliefs; ctx.guideWeight = 0.85;
      let sol = cellDFSRestarts(P, grid, Math.min(dfsEnd, P.work + (dfsEnd - P.work) * 0.55), ctx);
      if (!sol && P.work < dfsEnd) sol = cellDFS(P, grid, dfsEnd, ctx, 250000);
      ctx.focus = null; ctx.guide = null; ctx.guideWeight = 0.4;
      if (sol) return { grid: sol, solved: true, work: P.work, P, bestU: 0, nodes: ctx.nodes, E: 0 };
    }
  }
  if (P.work < budget && lsBest && lsBest.E <= 24) {
    // Block-branching DFS with probing, focused on violated/low-belief
    // cells, guide = LS best; a few restarts with noise.
    const A = lsBest.grid;
    const focus = new Uint8Array(P.N);
    for (let i = 0; i < P.N; i++) {
      if (grid[i] !== 0) continue;
      const y = (i / P.W) | 0, x = i % P.W;
      if (Math.abs(rBeliefs[i]) < 4 || lineCostOf(P, A, grid, y) > 0 || lineCostOf(P, A, grid, P.H + x) > 0) focus[i] = 1;
    }
    ctx.focus = focus; ctx.guide = A; ctx.beliefs = rBeliefs; ctx.guideWeight = 0.85;
    let sol = null;
    for (let r = 0; r < 3 && P.work < dfsEnd && !sol; r++) {
      ctx.restart = r; rngState = 777000 + r * 131 + variant * 1000003;
      sol = dfs(P, grid, Math.min(dfsEnd, P.work + (dfsEnd - P.work) * (r === 2 ? 1 : 0.45)), ctx);
      if (ctx.provenUnsat) break;
    }
    ctx.restart = 0; ctx.focus = null; ctx.guide = null; ctx.guideWeight = 0.4;
    if (sol) return { grid: sol, solved: true, work: P.work, P, bestU: 0, nodes: ctx.nodes, E: 0 };
  }
  if (P.work < budget && lsBest && lsBest.E <= 24) {
    const bp = bpPinSearch(pinEnd);
    if (bp) return { grid: bp, solved: true, work: P.work, P, bestU: 0, nodes: ctx.nodes, E: 0 };
  }
  if (P.work < budget && lsBest) {
    const sol = focusDFS(grid, lsBest.grid, focusEnd);
    if (sol) return { grid: sol, solved: true, work: P.work, P, bestU: 0, nodes: ctx.nodes, E: 0 };
    }
  // Finish near-complete CDCL grids: ctx.best is propagation-closed with
  // few unknowns; completing it (or proving it dead and learning from it)
  // is cheap and often decisive on plateau puzzles.
  if (P.work < budget && ctx.best && ctx.bestU <= 90) {
    ctx.guide = lsBest ? lsBest.grid : null; ctx.beliefs = rBeliefs; ctx.focus = null; ctx.guideWeight = 0.85;
    let sol = cellDFSRestarts(P, ctx.best.slice(), Math.min(lcEnd, P.work + (lcEnd - P.work) * 0.55), ctx);
    if (!sol && P.work < lcEnd) sol = cellDFS(P, grid, Math.min(lcEnd, P.work + (lcEnd - P.work) * 0.6), ctx, 150000);
    if (!sol && P.work < lcEnd && ctx.best && ctx.bestU <= 60) sol = cellDFS(P, ctx.best.slice(), lcEnd, ctx, 200000);
    ctx.guide = null; ctx.guideWeight = 0.4;
    if (sol) return { grid: sol, solved: true, work: P.work, P, bestU: 0, nodes: ctx.nodes, E: 0 };
    if (P.work < lcEnd && lsBest && lsBest.E <= 12) {
      const fdA = flipDFS(lsBest.grid.slice(), Math.min(lcEnd, P.work + (lcEnd - P.work) * 0.4));
      if (fdA) return { grid: fdA, solved: true, work: P.work, P, bestU: 0, nodes: ctx.nodes, E: 0 };
    }
    // Complete the near-solved CDCL grid by belief sign: a different basin
    // than the LS best for the completion-space closers.
    if (P.work < lcEnd && ctx.best) {
      const A2 = ctx.best.slice();
      for (let i = 0; i < P.N; i++) if (!A2[i]) A2[i] = rBeliefs[i] >= 0 ? 1 : 2;
      let e2 = 0; for (let li = 0; li < P.nLines; li++) e2 += lineCostOf(P, A2, grid, li);
      if (e2 <= 30) {
        const fd = flipDFS(A2, Math.min(lcEnd, P.work + (lcEnd - P.work) * 0.45));
        if (fd) return { grid: fd, solved: true, work: P.work, P, bestU: 0, nodes: ctx.nodes, E: 0 };
        const rd = repairDFS(A2, Math.min(lcEnd, P.work + (lcEnd - P.work) * 0.5));
        if (rd) return { grid: rd, solved: true, work: P.work, P, bestU: 0, nodes: ctx.nodes, E: 0 };
        const wr2 = wallRepair(A2, Math.min(lcEnd, P.work + (lcEnd - P.work) * 0.5));
        if (wr2) return { grid: wr2, solved: true, work: P.work, P, bestU: 0, nodes: ctx.nodes, E: 0 };
        const bel2 = new Float64Array(P.N);
        for (let i = 0; i < P.N; i++) bel2[i] = (A2[i] === 1 ? 3 : -3) + rBeliefs[i] * 0.05;
        const lc2 = lsComplete(P, grid, bel2, lcEnd, 24680 + variant * 1000003);
        if (lc2.E === 0 && P.verify(lc2.grid)) return { grid: lc2.grid, solved: true, work: P.work, P, bestU: 0, nodes: ctx.nodes, E: 0 };
        if (lc2.E < lsBest.E) lsBest = lc2;
      }
    }
  }
  // Early completion-style LS with a real slice (was starved at the end in v2)
  if (P.work < budget && lsBest && lsBest.E <= 28) {
    const lc0 = lsComplete(P, grid, rBeliefs, Math.min(lcEnd, P.work + Math.min((lcEnd - P.work) * 0.55, 75_000_000)), 5150 + variant * 1000003);
    if (lc0.E === 0 && P.verify(lc0.grid)) return { grid: lc0.grid, solved: true, work: P.work, P, bestU: 0, nodes: ctx.nodes, E: 0 };
    lsBests.push(lc0);
    if (lc0.E < lsBest.E) lsBest = lc0;
    if (lc0.E <= 24) {
      const A2 = lc0.grid.slice();
      const fd0 = flipDFS(A2, Math.min(lcEnd, P.work + Math.min((lcEnd - P.work) * 0.4, 65_000_000)));
      if (fd0) return { grid: fd0, solved: true, work: P.work, P, bestU: 0, nodes: ctx.nodes, E: 0 };
      const rd0 = repairDFS(A2, Math.min(lcEnd, P.work + Math.min((lcEnd - P.work) * 0.35, 50_000_000)));
      if (rd0) return { grid: rd0, solved: true, work: P.work, P, bestU: 0, nodes: ctx.nodes, E: 0 };
      const rr0 = regionRepair(A2, Math.min(lcEnd, P.work + Math.min((lcEnd - P.work) * 0.35, 55_000_000)));
      if (rr0) return { grid: rr0, solved: true, work: P.work, P, bestU: 0, nodes: ctx.nodes, E: 0 };
      const ac0 = astarComplete(A2, Math.min(lcEnd, P.work + Math.min((lcEnd - P.work) * 0.2, 25_000_000)));
      if (ac0) return { grid: ac0, solved: true, work: P.work, P, bestU: 0, nodes: ctx.nodes, E: 0 };
      const cs0 = completionSearch(A2, Math.min(lcEnd, P.work + Math.min((lcEnd - P.work) * 0.15, 15_000_000)));
      if (cs0) return { grid: cs0, solved: true, work: P.work, P, bestU: 0, nodes: ctx.nodes, E: 0 };
      const rd0b = repairDFS(A2, Math.min(lcEnd, P.work + Math.min((lcEnd - P.work) * 0.4, 55_000_000)));
      if (rd0b) return { grid: rd0b, solved: true, work: P.work, P, bestU: 0, nodes: ctx.nodes, E: 0 };
    }
  }
  if (P.work < budget) {
    const s2 = lsRound(777001, 0.30, altBeliefs, 1.45, ls2End);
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
    const lnsBudget = Math.min(budget, P.work + Math.min((budget - P.work) * 0.4, 75_000_000));
    let lnsSolved = null;
    for (let iter = 0; iter < 40 && P.work < lnsBudget; iter++) {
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
    const sol = bpDecimate(P, grid, Math.min(budget, P.work + Math.min((budget - P.work) * 0.4, 110_000_000)), ctx);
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
      const pf = pairFlip(A2, Math.min(budget, P.work + Math.min((budget - P.work) * 0.08, 8_000_000)));
      if (pf) return { grid: pf, solved: true, work: P.work, P, bestU: 0, nodes: ctx.nodes, E: 0 };
      const cs = completionSearch(A2, Math.min(budget, P.work + Math.min((budget - P.work) * 0.3, 40_000_000)));
      if (cs) return { grid: cs, solved: true, work: P.work, P, bestU: 0, nodes: ctx.nodes, E: 0 };
      const rd = repairDFS(A2, Math.min(budget, P.work + Math.min((budget - P.work) * 0.4, 55_000_000)));
      if (rd) return { grid: rd, solved: true, work: P.work, P, bestU: 0, nodes: ctx.nodes, E: 0 };
    }
  }
  // Extra diverse LS rounds while budget remains
  {
    const extraSeeds = [20260707, 987123, 555001, 777777];
    const extraBels = [alt2Beliefs, beliefs, reinfBeliefs, rBeliefs];
    const extraTemps = [1.1, 0.85, 1.6, 0.6];
    for (let ei = 0; ei < extraSeeds.length && P.work < budget * 0.9; ei++) {
      const sx = lsRound(extraSeeds[ei], 0.14, extraBels[ei], extraTemps[ei]);
      if (sx) return { grid: sx, solved: true, work: P.work, P, bestU: 0, nodes: ctx.nodes, E: 0 };
      if (P.work < budget * 0.9 && lsBest) {
        const sfx = focusDFS(grid, lsBest.grid, Math.min(budget, P.work + Math.min((budget - P.work) * 0.3, 50_000_000)));
        if (sfx) return { grid: sfx, solved: true, work: P.work, P, bestU: 0, nodes: ctx.nodes, E: 0 };
      }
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
const TOTAL_BUDGET = 1_450_000_000;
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
  // Pass 1: 48% of the budget by weight, roll-forward.
  let remaining = TOTAL_BUDGET * 0.48;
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
  const eOf = (r) => (r.E !== undefined && r.E !== null && r.E < 1e8) ? r.E : (r.bestU ?? 1e9) / 20;
  if (unsolved.length && pool > 5_000_000) {
    for (const q of unsolved) {
      if (pool <= 0) break;
      const share = Math.max(30_000_000, pool * 0.5);
      const res = runOne(q, share, q.p.W * q.p.H > 2600 ? 1 : 0);
      pool -= Math.min(share, res.work ?? share);
      const prev = results.get(q.id);
      if (res.solved || eOf(res) < eOf(prev)) results.set(q.id, res);
    }
  }
  // Pass 4 will follow pass 3 below.
  // Pass 3: any pool left goes to still-unsolved puzzles with a third variant.
  const unsolved3 = order.map(i => puzzles[i]).filter(q => !results.get(q.id).solved)
    .sort((a, b) => closeness(a) - closeness(b) || (b.p.W * b.p.H) - (a.p.W * a.p.H));
  if (unsolved3.length && pool > 20_000_000) {
    for (const q of unsolved3) {
      if (pool <= 0) break;
      const share = Math.max(30_000_000, pool * 0.55);
      const res = runOne(q, share, q.p.W * q.p.H > 2600 ? 2 : 1);
      pool -= Math.min(share, res.work ?? share);
      const prev = results.get(q.id);
      if (res.solved || eOf(res) < eOf(prev)) results.set(q.id, res);
    }
  }
  // Pass 4: final pool to still-unsolved puzzles with a fourth variant.
  const unsolved4 = order.map(i => puzzles[i]).filter(q => !results.get(q.id).solved)
    .sort((a, b) => closeness(a) - closeness(b) || (b.p.W * b.p.H) - (a.p.W * a.p.H));
  if (unsolved4.length && pool > 20_000_000) {
    for (const q of unsolved4) {
      if (pool <= 0) break;
      const share = Math.max(30_000_000, pool * 0.7);
      const res = runOne(q, share, q.p.W * q.p.H > 2600 ? 3 : 2);
      pool -= Math.min(share, res.work ?? share);
      const prev = results.get(q.id);
      if (res.solved || eOf(res) < eOf(prev)) results.set(q.id, res);
    }
  }
  // Passes 5-6: spend the remaining pool on still-unsolved puzzles.
  for (const [passVariant, frac] of [[1, 0.85], [4, 1.0]]) {
    const uns = order.map(i => puzzles[i]).filter(q => !results.get(q.id).solved)
      .sort((a, b) => closeness(a) - closeness(b) || (b.p.W * b.p.H) - (a.p.W * a.p.H));
    if (!uns.length || pool <= 20_000_000) break;
    for (const q of uns) {
      if (pool <= 0) break;
      const share = Math.max(30_000_000, pool * frac);
      const res = runOne(q, share, q.p.W * q.p.H > 2600 ? passVariant : 0);
      pool -= Math.min(share, res.work ?? share);
      const prev = results.get(q.id);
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
