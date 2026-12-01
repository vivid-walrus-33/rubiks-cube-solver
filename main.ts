// Rubik's Cube solver — my own two-phase solver (Kociemba's algorithm, implemented
// from scratch in this file). For each scrambled cube it searches, in three
// relabellings of the cube (three choices of which opposite faces are U/D), for
// the shortest solution it can find within a fixed node budget per relabelling,
// and keeps the shortest of the three. The search is budgeted by nodes, never
// by the clock, so repeated runs write identical bytes.
//
// Usage (as the grader runs it): node main.ts — reads /input/<id>/cube.txt,
// writes /output/<id>/solution.txt. MAKEFUN_INPUT_DIR / MAKEFUN_OUTPUT_DIR
// override the directories for local runs.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ------------------------------------------------------------------ faces/moves
// Faces in Kociemba order. A move is face*3+power: power 0 = quarter turn
// clockwise as seen looking at the face, 1 = half turn, 2 = counter-clockwise.
const FACES = 'URFDLB';
const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];

// Corners URF UFL ULB UBR DFR DLF DBL DRB; edges UR UF UL UB DR DF DL DB FR FL BL BR.
const NC = 8, NE = 12;
// Quarter-turn cubie permutations, in Kociemba's convention: after the turn the
// cubie at position `to` is the one that was at `from`, with the orientation
// change listed. (Standard cube data; the search, tables and driver are mine.)
const QT = [
  // U
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  // R
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2],
    ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  // F
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0],
    ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  // D
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  // L
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0],
    ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  // B
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1],
    ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];
// The 18 moves, each as cubie permutations, built by composing quarter turns.
const MV = [];
for (let f = 0; f < 6; f++) {
  let cp = [0, 1, 2, 3, 4, 5, 6, 7], co = [0, 0, 0, 0, 0, 0, 0, 0];
  let ep = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
  for (let p = 0; p < 3; p++) {
    const q = QT[f];
    const ncp = new Array(8), nco = new Array(8), nep = new Array(12), neo = new Array(12);
    for (let i = 0; i < 8; i++) { ncp[i] = cp[q.cp[i]]; nco[i] = (co[q.cp[i]] + q.co[i]) % 3; }
    for (let i = 0; i < 12; i++) { nep[i] = ep[q.ep[i]]; neo[i] = (eo[q.ep[i]] + q.eo[i]) % 2; }
    cp = ncp; co = nco; ep = nep; eo = neo;
    MV.push({ cp: cp.slice(), co: co.slice(), ep: ep.slice(), eo: eo.slice() });
  }
}
const invMove = (m) => { const f = (m / 3) | 0, p = m % 3; return f * 3 + (p === 1 ? 1 : 2 - p); };

// Apply move m to the four cubie arrays (in place).
function applyMove(cp, co, ep, eo, m) {
  const v = MV[m];
  const ocp = cp.slice(), oco = co.slice(), oep = ep.slice(), oeo = eo.slice();
  for (let i = 0; i < 8; i++) { cp[i] = ocp[v.cp[i]]; co[i] = (oco[v.cp[i]] + v.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[i] = oep[v.ep[i]]; eo[i] = (oeo[v.ep[i]] + v.eo[i]) % 2; }
}

// ------------------------------------------------------------------ facelets
// Facelet index of face f (0..5), row r, col c, in the net of the checker.
const fi = (f, r, c) => f * 9 + r * 3 + c;
const CORNER_FACELET = [
  [fi(0, 2, 2), fi(1, 0, 0), fi(2, 0, 2)], [fi(0, 2, 0), fi(2, 0, 0), fi(4, 0, 2)],
  [fi(0, 0, 0), fi(4, 0, 0), fi(5, 0, 2)], [fi(0, 0, 2), fi(5, 0, 0), fi(1, 0, 2)],
  [fi(3, 0, 2), fi(2, 2, 2), fi(1, 2, 0)], [fi(3, 0, 0), fi(4, 2, 2), fi(2, 2, 0)],
  [fi(3, 2, 0), fi(5, 2, 2), fi(4, 2, 0)], [fi(3, 2, 2), fi(1, 2, 2), fi(5, 2, 0)],
];
const EDGE_FACELET = [
  [fi(0, 1, 2), fi(1, 0, 1)], [fi(0, 2, 1), fi(2, 0, 1)], [fi(0, 1, 0), fi(4, 0, 1)],
  [fi(0, 0, 1), fi(5, 0, 1)], [fi(3, 1, 2), fi(1, 2, 1)], [fi(3, 0, 1), fi(2, 2, 1)],
  [fi(3, 1, 0), fi(4, 2, 1)], [fi(3, 2, 1), fi(5, 2, 1)], [fi(2, 1, 2), fi(1, 1, 0)],
  [fi(2, 1, 0), fi(4, 1, 2)], [fi(5, 1, 2), fi(4, 1, 0)], [fi(5, 1, 0), fi(1, 1, 2)],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

// Parse a 54-letter facelet string into cubie arrays; null when it names no cube.
function parseFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  const seenC = new Set(), seenE = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const a = s[CORNER_FACELET[i][ori]], b = s[CORNER_FACELET[i][(ori + 1) % 3]], c = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex((cc) => cc[0] === a && cc[1] === b && cc[2] === c);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j); cp[i] = j; co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]], b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) { j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a); o = 1; }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j); ep[i] = j; eo[i] = o;
  }
  return { cp, co, ep, eo };
}
function isSolved(cp, co, ep, eo) {
  for (let i = 0; i < 8; i++) if (cp[i] !== i || co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (ep[i] !== i || eo[i] !== 0) return false;
  return true;
}

// ------------------------------------------------------------------ combinatorics
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320, 362880, 3628800, 39916800, 479001600];
const Cnk = (n, k) => {
  if (k < 0 || k > n) return 0;
  if (k > n - k) k = n - k;
  let r = 1;
  for (let i = 0; i < k; i++) r = (r * (n - i)) / (i + 1);
  return r;
};
// Ordered placement of `m` distinct pieces (values lo..lo+m-1) among `n` slots:
// index = comb(slots) * m! + lehmer(order). `slots` = sorted slot indices.
function placeIndex(slots, order, m) {
  let comb = 0;
  for (let k = 0; k < m; k++) comb += Cnk(slots[k], k + 1);
  let perm = 0;
  const pool = [];
  for (let v = 0; v < m; v++) pool.push(v);
  for (let k = 0; k < m; k++) {
    const c = pool.indexOf(order[k]);
    perm += c * FACT[m - 1 - k];
    pool.splice(c, 1);
  }
  return comb * FACT[m] + perm;
}
function unplace(index, m, n) {
  const perm = index % FACT[m];
  let comb = (index / FACT[m]) | 0;
  const slots = new Array(m);
  let x = m;
  for (let j = n - 1; j >= 0 && x > 0; j--) {
    const c = Cnk(j, x);
    if (comb >= c) { slots[--x] = j; comb -= c; }
  }
  const order = [];
  const pool = [];
  for (let v = 0; v < m; v++) pool.push(v);
  let p = perm;
  for (let k = 0; k < m; k++) {
    const f = FACT[m - 1 - k];
    const c = (p / f) | 0;
    order.push(pool.splice(c, 1)[0]);
    p -= c * f;
  }
  return { slots, order };
}
// Coordinate of a set of pieces (values lo..lo+m-1) in array `arr` (length n):
// slots where arr holds one of them, in order, and the values in slot order.
function coordOf(arr, lo, m, n) {
  const slots = [], order = [];
  for (let i = 0; i < n; i++) if (arr[i] >= lo && arr[i] < lo + m) { slots.push(i); order.push(arr[i] - lo); }
  return placeIndex(slots, order, m);
}
function setPieces(arr, lo, m, n, index, fill) {
  const { slots, order } = unplace(index, m, n);
  const placed = new Set(slots);
  let fi2 = 0;
  for (let i = 0; i < n; i++) {
    if (placed.has(i)) arr[i] = lo + order[slots.indexOf(i)];
    else arr[i] = fill[fi2++];
  }
}

// ------------------------------------------------------------------ coordinates
// twist: co[0..6] base 3 (2187). flip: eo[0..10] base 2 (2048).
// slice edges FR FL BL BR (values 8..11): placement among 12 edge slots (11880),
// its combination part (0..494) is the "slice" coordinate.
// URF..DLF corners (0..5): placement among 8 corner slots (20160).
// UR..DF edges (0..5): placement among the 8 non-slice edge slots (20160).
// UR..UL edges (0..2): placement among 12 edge slots (1320).
// UB..DF edges (3..5): placement among 12 edge slots (1320).
const N_TWIST = 2187, N_FLIP = 2048, N_SLICE = 495, N_FRBR = 11880;
const N_URF = 20160, N_URDF = 20160, N_URUL = 1320, N_UBDF = 1320, N_SLICEPERM = 24;
const SLICE_HOME = 494; // combination of slots {8,9,10,11}: C(8,1)+C(9,2)+C(10,3)+C(11,4)

function getTwist(co) { let v = 0; for (let i = 0; i < 7; i++) v = 3 * v + co[i]; return v; }
function setTwist(co, v) {
  let s = 0;
  for (let i = 6; i >= 0; i--) { co[i] = v % 3; s += co[i]; v = (v / 3) | 0; }
  co[7] = (3 - (s % 3)) % 3;
}
function getFlip(eo) { let v = 0; for (let i = 0; i < 11; i++) v = 2 * v + eo[i]; return v; }
function setFlip(eo, v) {
  let s = 0;
  for (let i = 10; i >= 0; i--) { eo[i] = v % 2; s += eo[i]; v = (v / 2) | 0; }
  eo[11] = (2 - (s % 2)) % 2;
}
const getFRBR = (ep) => coordOf(ep, 8, 4, 12);
function setFRBR(ep, v) { setPieces(ep, 8, 4, 12, v, [0, 1, 2, 3, 4, 5, 6, 7]); }
const getURF = (cp) => coordOf(cp, 0, 6, 8);
function setURF(cp, v) { setPieces(cp, 0, 6, 8, v, [6, 7]); }
// UR..DF among the 8 non-slice edge slots (positions 0..7). ep must have the
// slice edges at home when this is read or written.
const NONSLICE = [0, 1, 2, 3, 4, 5, 6, 7];
function getURDF(ep) {
  const sub = NONSLICE.map((i) => ep[i]);
  return coordOf(sub, 0, 6, 8);
}
function setURDF(ep, v) {
  const sub = new Array(8);
  setPieces(sub, 0, 6, 8, v, [6, 7]);
  for (let k = 0; k < 8; k++) ep[NONSLICE[k]] = sub[k];
  ep[8] = 8; ep[9] = 9; ep[10] = 10; ep[11] = 11;
}
const getURUL = (ep) => coordOf(ep, 0, 3, 12);
function setURUL(ep, v) { setPieces(ep, 0, 3, 12, v, [3, 4, 5, 6, 7, 8, 9, 10, 11]); }
const getUBDF = (ep) => coordOf(ep, 3, 3, 12);
function setUBDF(ep, v) { setPieces(ep, 3, 3, 12, v, [0, 1, 2, 6, 7, 8, 9, 10, 11]); }
function cornerParity(cp) {
  let s = 0;
  for (let i = 7; i >= 1; i--) for (let j = i - 1; j >= 0; j--) if (cp[j] > cp[i]) s++;
  return s % 2;
}
// UR..DF coordinate from URtoUL + UBtoDF: decode both, merge the six edge
// positions, re-encode among the 8 non-slice slots. -1 when they overlap.
function mergeURDF(urul, ubdf) {
  const a = unplace(urul, 3, 12), b = unplace(ubdf, 3, 12);
  const slots = [], order = [];
  for (let k = 0; k < 3; k++) { slots.push(a.slots[k]); order.push(a.order[k]); }
  for (let k = 0; k < 3; k++) {
    if (a.slots.includes(b.slots[k])) return -1;
    slots.push(b.slots[k]); order.push(3 + b.order[k]);
  }
  // keep only non-slice slots, in increasing slot order, with their values
  const pairs = slots.map((s, i) => [s, order[i]]).filter(([s]) => s < 8).sort((x, y) => x[0] - y[0]);
  if (pairs.length !== 6) return -1;
  return placeIndex(pairs.map((p) => p[0]), pairs.map((p) => p[1]), 6);
}

// ------------------------------------------------------------------ move tables
// Phase-2 moves: U U2 U' R2 F2 D D2 D' L2 B2.
const MOVES2 = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];
const IN2 = new Uint8Array(18);
for (const m of MOVES2) IN2[m] = 1;
const PARITY_MOVE = [
  [1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1],
  [0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0],
];
// Moves allowed after a move of face f: no face twice running, opposite faces
// only in the order U D, R L, F B (face 6 = no previous move).
function nextMoves(moves, last) {
  const out = [];
  for (const m of moves) {
    const f = (m / 3) | 0;
    if (last === 6 || (f !== last && f !== last - 3)) out.push(m);
  }
  return out;
}
const NEXT1 = Array.from({ length: 7 }, (_, last) => nextMoves(Array.from({ length: 18 }, (_, m) => m), last));
const NEXT2 = Array.from({ length: 7 }, (_, last) => nextMoves(MOVES2, last));

const T = {};
function buildMoveTables() {
  const cp = [0, 1, 2, 3, 4, 5, 6, 7], co = [0, 0, 0, 0, 0, 0, 0, 0];
  const ep = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
  const build = (size, set, get, moves) => {
    const tab = new Int32Array(size * 18);
    for (let i = 0; i < size; i++) {
      set(i);
      for (const m of moves) {
        applyMove(cp, co, ep, eo, m);
        tab[i * 18 + m] = get();
        applyMove(cp, co, ep, eo, invMove(m));
      }
    }
    return tab;
  };
  const solved = () => {
    for (let i = 0; i < 8; i++) { cp[i] = i; co[i] = 0; }
    for (let i = 0; i < 12; i++) { ep[i] = i; eo[i] = 0; }
  };
  solved();
  T.twist = build(N_TWIST, (i) => { solved(); setTwist(co, i); }, () => getTwist(co), Array.from({ length: 18 }, (_, m) => m));
  T.flip = build(N_FLIP, (i) => { solved(); setFlip(eo, i); }, () => getFlip(eo), Array.from({ length: 18 }, (_, m) => m));
  T.frbr = build(N_FRBR, (i) => { solved(); setFRBR(ep, i); }, () => getFRBR(ep), Array.from({ length: 18 }, (_, m) => m));
  T.urf = build(N_URF, (i) => { solved(); setURF(cp, i); }, () => getURF(cp), Array.from({ length: 18 }, (_, m) => m));
  T.urdf = build(N_URDF, (i) => { solved(); setURDF(ep, i); }, () => getURDF(ep), MOVES2);
  T.urul = build(N_URUL, (i) => { solved(); setURUL(ep, i); }, () => getURUL(ep), Array.from({ length: 18 }, (_, m) => m));
  T.ubdf = build(N_UBDF, (i) => { solved(); setUBDF(ep, i); }, () => getUBDF(ep), Array.from({ length: 18 }, (_, m) => m));
}

// Breadth-first pruning table: distance from `start` (the solved state for
// the coordinates it covers). `next(i, m)` gives the successor coordinate.
function buildPruning(size, moves, next, start) {
  const tab = new Uint8Array(size).fill(255);
  tab[start] = 0;
  let queue = [start], depth = 0;
  while (queue.length) {
    const nxt = [];
    for (const i of queue) {
      for (const m of moves) {
        const j = next(i, m);
        if (tab[j] === 255) { tab[j] = depth + 1; nxt.push(j); }
      }
    }
    queue = nxt;
    depth++;
  }
  return tab;
}
function buildPruningTables() {
  const all = Array.from({ length: 18 }, (_, m) => m);
  // Phase 1: index = coord * 495 + slice, coord = flip or twist. The solved
  // slice combination is SLICE_HOME (494), so the BFS starts there.
  T.sliceFlip = buildPruning(N_FLIP * N_SLICE, all, (i, m) => {
    const slice = i % N_SLICE, flip = (i / N_SLICE) | 0;
    return T.flip[flip * 18 + m] * N_SLICE + ((T.frbr[(slice * N_SLICEPERM) * 18 + m] / N_SLICEPERM) | 0);
  }, SLICE_HOME);
  T.sliceTwist = buildPruning(N_TWIST * N_SLICE, all, (i, m) => {
    const slice = i % N_SLICE, twist = (i / N_SLICE) | 0;
    return T.twist[twist * 18 + m] * N_SLICE + ((T.frbr[(slice * N_SLICEPERM) * 18 + m] / N_SLICEPERM) | 0);
  }, SLICE_HOME);
  // Phase 2: index = ((coord * 24 + slicePerm) * 2 + parity). In phase 2 the
  // slice combination is fixed at SLICE_HOME, so the FRtoBR value is
  // SLICE_HOME * 24 + slicePerm.
  const p2next = (coordTab) => (i, m) => {
    const parity = i % 2;
    const slicePerm = ((i / 2) | 0) % N_SLICEPERM;
    const c = ((i / 2 / N_SLICEPERM) | 0);
    const fr = T.frbr[(SLICE_HOME * N_SLICEPERM + slicePerm) * 18 + m];
    return (coordTab[c * 18 + m] * N_SLICEPERM + (fr % N_SLICEPERM)) * 2 + PARITY_MOVE[parity][m];
  };
  T.p2urdf = buildPruning(N_URDF * N_SLICEPERM * 2, MOVES2, p2next(T.urdf), 0);
  T.p2urf = buildPruning(N_URF * N_SLICEPERM * 2, MOVES2, p2next(T.urf), 0);
}
let tablesBuilt = false;
function initTables() {
  if (tablesBuilt) return;
  buildMoveTables();
  buildPruningTables();
  tablesBuilt = true;
}

// ------------------------------------------------------------------ the search
// Two-phase search with a node budget: phase 1 reaches the subgroup
// <U, D, R2, F2, L2, B2> (flip = twist = 0, slice edges in place), phase 2
// finishes inside it. Keeps the shortest solution found within the budget.
function solveCube(cp0, co0, ep0, eo0, nodeBudget, first) {
  initTables();
  const flip0 = getFlip(eo0), twist0 = getTwist(co0);
  const frbr0 = getFRBR(ep0), slice0 = (frbr0 / N_SLICEPERM) | 0;
  const parity0 = cornerParity(cp0);
  const urf0 = getURF(cp0), urul0 = getURUL(ep0), ubdf0 = getUBDF(ep0);
  const path = new Int8Array(64);
  let best = null, bestLen = 23, spent = 0, stop = false;
  const dist1 = (flip, twist, slice) =>
    Math.max(T.sliceFlip[flip * N_SLICE + slice], T.sliceTwist[twist * N_SLICE + slice]);
  const dist2 = (urdf, urf, slicePerm, parity) =>
    Math.max(
      T.p2urdf[((urdf * N_SLICEPERM + slicePerm) * 2) + parity],
      T.p2urf[((urf * N_SLICEPERM + slicePerm) * 2) + parity],
    );
  function phase2(depth, togo, urdf, urf, slicePerm, parity, last) {
    if (++spent > nodeBudget) { stop = true; return false; }
    if (togo === 0) return dist2(urdf, urf, slicePerm, parity) === 0;
    if (dist2(urdf, urf, slicePerm, parity) > togo) return false;
    for (const m of NEXT2[last]) {
      path[depth] = m;
      const fr = T.frbr[(SLICE_HOME * N_SLICEPERM + slicePerm) * 18 + m];
      if (phase2(depth + 1, togo - 1, T.urdf[urdf * 18 + m], T.urf[urf * 18 + m], fr % N_SLICEPERM, PARITY_MOVE[parity][m], (m / 3) | 0)) return true;
      if (stop) return false;
    }
    return false;
  }
  function startPhase2(d1) {
    let urf = urf0, frbr = frbr0, parity = parity0, urul = urul0, ubdf = ubdf0;
    for (let i = 0; i < d1; i++) {
      const m = path[i];
      urf = T.urf[urf * 18 + m];
      frbr = T.frbr[frbr * 18 + m];
      parity = PARITY_MOVE[parity][m];
      urul = T.urul[urul * 18 + m];
      ubdf = T.ubdf[ubdf * 18 + m];
    }
    const urdf = mergeURDF(urul, ubdf);
    if (urdf < 0) return;
    const slicePerm = frbr % N_SLICEPERM;
    const last = d1 === 0 ? 6 : (path[d1 - 1] / 3) | 0;
    const d2min = dist2(urdf, urf, slicePerm, parity);
    for (let d2 = d2min; d1 + d2 < bestLen; d2++) {
      if (phase2(d1, d2, urdf, urf, slicePerm, parity, last)) {
        best = Array.from(path.subarray(0, d1 + d2));
        bestLen = d1 + d2;
        if (first) stop = true;
        return;
      }
      if (stop) return;
    }
  }
  function phase1(depth, togo, flip, twist, slice, last) {
    if (++spent > nodeBudget) { stop = true; return; }
    if (togo === 0) {
      if (dist1(flip, twist, slice) === 0 && (depth === 0 || !IN2[path[depth - 1]])) startPhase2(depth);
      return;
    }
    if (dist1(flip, twist, slice) > togo) return;
    for (const m of NEXT1[last]) {
      path[depth] = m;
      phase1(depth + 1, togo - 1, T.flip[flip * 18 + m], T.twist[twist * 18 + m],
        (T.frbr[(slice * N_SLICEPERM) * 18 + m] / N_SLICEPERM) | 0, (m / 3) | 0);
      if (stop) return;
    }
  }
  for (let d1 = 0; d1 < bestLen && !stop; d1++) phase1(0, d1, flip0, twist0, slice0, 6);
  return { moves: best, nodes: spent };
}

// ------------------------------------------------------------------ relabelling
// A relabelling is a rotation of the face names: the cube is re-read with a
// different pair of opposite faces as U/D, which gives the two-phase search a
// different subgroup and often a shorter solution. Geometry of the 54
// facelets: position (x, y, z) and outward normal, in Kociemba's net.
function faceletGeom(i) {
  const f = (i / 9) | 0, r = ((i % 9) / 3) | 0, c = i % 3;
  if (f === 0) return [[c - 1, 1, r - 1], [0, 1, 0]];
  if (f === 3) return [[c - 1, -1, 1 - r], [0, -1, 0]];
  if (f === 2) return [[c - 1, 1 - r, 1], [0, 0, 1]];
  if (f === 5) return [[1 - c, 1 - r, -1], [0, 0, -1]];
  if (f === 1) return [[1, 1 - r, 1 - c], [1, 0, 0]];
  return [[-1, 1 - r, c - 1], [-1, 0, 0]];
}
const rotVec = (v, R) => [
  R[0][0] * v[0] + R[0][1] * v[1] + R[0][2] * v[2],
  R[1][0] * v[0] + R[1][1] * v[1] + R[1][2] * v[2],
  R[2][0] * v[0] + R[2][1] * v[1] + R[2][2] * v[2],
];
const vkey = (v) => v.join(',');
const NORMALS = [[0, 1, 0], [1, 0, 0], [0, 0, 1], [0, -1, 0], [-1, 0, 0], [0, 0, -1]];
function renameFor(R) {
  const m = {};
  for (let i = 0; i < 6; i++) {
    const nn = rotVec(NORMALS[i], R);
    const j = NORMALS.findIndex((v) => v[0] === nn[0] && v[1] === nn[1] && v[2] === nn[2]);
    m[FACES[i]] = FACES[j];
  }
  return m;
}
function relabelFacelets(s, R) {
  const posMap = new Map();
  for (let j = 0; j < 54; j++) {
    const [p, n] = faceletGeom(j);
    posMap.set(vkey(rotVec(p, R)) + '|' + vkey(rotVec(n, R)), j);
  }
  const ren = renameFor(R);
  let out = '';
  for (let i = 0; i < 54; i++) {
    const [p, n] = faceletGeom(i);
    out += ren[s[posMap.get(vkey(p) + '|' + vkey(n))]];
  }
  return out;
}
function mapMovesBack(moves, R) {
  const ren = renameFor(R);
  const inv = {};
  for (const k in ren) inv[ren[k]] = k;
  return moves.map((m) => FACES.indexOf(inv[FACES[(m / 3) | 0]]) * 3 + (m % 3));
}
// Rotations giving the three U/D axes: identity, around X, around Z.
const AXES = [
  [[1, 0, 0], [0, 1, 0], [0, 0, 1]],
  [[1, 0, 0], [0, 0, -1], [0, 1, 0]],
  [[0, -1, 0], [1, 0, 0], [0, 0, 1]],
];
const NODES_PER_AXIS = 10000000;

// Solve one cube in all three relabellings, keep the shortest solution.
function solveOneCube(facelets) {
  const orig = parseFacelets(facelets);
  if (orig === null) return null;
  let best = null;
  for (const R of AXES) {
    const relabelled = relabelFacelets(facelets, R);
    const c = parseFacelets(relabelled);
    if (c === null) continue;
    const { moves } = solveCube(c.cp, c.co, c.ep, c.eo, NODES_PER_AXIS, false);
    if (moves === null) continue;
    const back = mapMovesBack(moves, R);
    // Verify against the original cube before trusting the relabelling.
    const v = parseFacelets(facelets);
    applyMoveSeq(v, back);
    if (!isSolved(v.cp, v.co, v.ep, v.eo)) continue;
    if (best === null || back.length < best.length) best = back;
  }
  if (best === null) {
    // Last resort, once per cube: a first-solution search on the original
    // orientation, so a cube is never left unanswered for lack of nodes.
    const fb = solveCube(orig.cp, orig.co, orig.ep, orig.eo, 30000000, true);
    if (fb.moves !== null) {
      const v = parseFacelets(facelets);
      applyMoveSeq(v, fb.moves);
      if (isSolved(v.cp, v.co, v.ep, v.eo)) best = fb.moves;
    }
  }
  return best;
}
function applyMoveSeq(cube, moves) {
  for (const m of moves) applyMove(cube.cp, cube.co, cube.ep, cube.eo, m);
}

// ------------------------------------------------------------------ driver
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const facelets = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
  const moves = solveOneCube(facelets);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), (moves ?? []).map(moveName).join(' ') + '\n');
}
