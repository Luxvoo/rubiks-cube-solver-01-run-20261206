// Rubik's cube solver: cubie model + Kociemba-style two-phase search.
// Move tables, coordinate tables and pruning tables are all derived at
// startup from a geometric facelet model, so the repo carries no tables.

import { readdirSync, readFileSync, mkdirSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const FACES = ['U', 'R', 'F', 'D', 'L', 'B'];
const AXES = [[0, 1, 0], [1, 0, 0], [0, 0, 1], [0, -1, 0], [-1, 0, 0], [0, 0, -1]];
const POW3 = [1, 3, 9, 27, 81, 243, 729];
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const SLICE_GOAL = 494;
const PHASE2_MOVES = [0, 1, 2, 9, 10, 11, 4, 7, 13, 16];

// ---- facelet geometry ----------------------------------------------------
// Facelet i has a surface position and an outward normal, both integer
// vectors with coordinates in {-1,0,1}. Faces are laid out in Kociemba's
// order U,R,F,D,L,B, each row-major as seen looking at that face.
const POS = [];
const NOR = [];
const KEY2IDX = new Map();
function addFacelet(p, n) {
  KEY2IDX.set(p.join(',') + '|' + n.join(','), POS.length);
  POS.push(p);
  NOR.push(n);
}
for (let r = 0; r < 3; r++) for (let c = 0; c < 3; c++) addFacelet([c - 1, 1, r - 1], [0, 1, 0]); // U
for (let r = 0; r < 3; r++) for (let c = 0; c < 3; c++) addFacelet([1, 1 - r, 1 - c], [1, 0, 0]); // R
for (let r = 0; r < 3; r++) for (let c = 0; c < 3; c++) addFacelet([c - 1, 1 - r, 1], [0, 0, 1]); // F
for (let r = 0; r < 3; r++) for (let c = 0; c < 3; c++) addFacelet([c - 1, -1, 1 - r], [0, -1, 0]); // D
for (let r = 0; r < 3; r++) for (let c = 0; c < 3; c++) addFacelet([-1, 1 - r, c - 1], [-1, 0, 0]); // L
for (let r = 0; r < 3; r++) for (let c = 0; c < 3; c++) addFacelet([1 - c, 1 - r, -1], [0, 0, -1]); // B

function dot(a, b) { return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]; }
// Rotate v by -90 degrees about unit axis a (clockwise seen from outside).
function rotCW(a, v) {
  const d = dot(a, v);
  return [
    a[0] * d - (a[1] * v[2] - a[2] * v[1]),
    a[1] * d - (a[2] * v[0] - a[0] * v[2]),
    a[2] * d - (a[0] * v[1] - a[1] * v[0]),
  ];
}
// faceletSrc[m][j] = facelet whose sticker lands on j after move m.
const faceletSrc = [];
for (let face = 0; face < 6; face++) {
  for (let power = 1; power <= 3; power++) {
    const src = new Int8Array(54);
    const axis = AXES[face];
    for (let i = 0; i < 54; i++) {
      let p = POS[i];
      let n = NOR[i];
      if (dot(p, axis) === 1) {
        for (let t = 0; t < power; t++) { p = rotCW(axis, p); n = rotCW(axis, n); }
      }
      src[KEY2IDX.get(p.join(',') + '|' + n.join(','))] = i;
    }
    faceletSrc.push(src);
  }
}

// ---- cubies ---------------------------------------------------------------
const CORNERS = [[8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11], [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51]];
const EDGES = [[5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25], [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14]];
function faceOf(i) { return (i / 9) | 0; }
function cubieColors(list) {
  return list.map((fl) => fl.map(faceOf));
}
const CORNER_COLORS = cubieColors(CORNERS);
const EDGE_COLORS = cubieColors(EDGES);
function primaryOf(colors) {
  if (colors.includes(0)) return 0;
  if (colors.includes(3)) return 3;
  if (colors.includes(2)) return 2;
  return 5;
}
function extractCubies(colors) {
  const cp = new Int8Array(8);
  const co = new Int8Array(8);
  const ep = new Int8Array(12);
  const eo = new Int8Array(12);
  for (let i = 0; i < 8; i++) {
    const cols = CORNERS[i].map((f) => colors[f]);
    for (let k = 0; k < 8; k++) {
      if (CORNER_COLORS[k].every((c) => cols.includes(c))) {
        cp[i] = k;
        co[i] = cols.indexOf(primaryOf(CORNER_COLORS[k]));
        break;
      }
    }
  }
  for (let i = 0; i < 12; i++) {
    const cols = EDGES[i].map((f) => colors[f]);
    for (let k = 0; k < 12; k++) {
      if (EDGE_COLORS[k].every((c) => cols.includes(c))) {
        ep[i] = k;
        eo[i] = cols.indexOf(primaryOf(EDGE_COLORS[k]));
        break;
      }
    }
  }
  return { cp, co, ep, eo };
}
// Cubie move tables, read off the solved cube after each facelet move.
const cpM = [];
const coM = [];
const epM = [];
const eoM = [];
for (let m = 0; m < 18; m++) {
  const colors = new Int8Array(54);
  for (let j = 0; j < 54; j++) colors[j] = faceOf(faceletSrc[m][j]);
  const s = extractCubies(colors);
  cpM.push(s.cp);
  coM.push(s.co);
  epM.push(s.ep);
  eoM.push(s.eo);
}
const tmpCp = new Int8Array(8);
const tmpCo = new Int8Array(8);
const tmpEp = new Int8Array(12);
const tmpEo = new Int8Array(12);
function applyMove(st, m) {
  for (let i = 0; i < 8; i++) {
    tmpCp[i] = st.cp[cpM[m][i]];
    tmpCo[i] = (st.co[cpM[m][i]] + coM[m][i]) % 3;
  }
  for (let i = 0; i < 12; i++) {
    tmpEp[i] = st.ep[epM[m][i]];
    tmpEo[i] = (st.eo[epM[m][i]] + eoM[m][i]) & 1;
  }
  st.cp.set(tmpCp);
  st.co.set(tmpCo);
  st.ep.set(tmpEp);
  st.eo.set(tmpEo);
}
const saveStack = [];
function saveState(st, depth) {
  if (!saveStack[depth]) {
    saveStack[depth] = { cp: new Int8Array(8), co: new Int8Array(8), ep: new Int8Array(12), eo: new Int8Array(12) };
  }
  const s = saveStack[depth];
  s.cp.set(st.cp);
  s.co.set(st.co);
  s.ep.set(st.ep);
  s.eo.set(st.eo);
}
function restoreState(st, depth) {
  const s = saveStack[depth];
  st.cp.set(s.cp);
  st.co.set(s.co);
  st.ep.set(s.ep);
  st.eo.set(s.eo);
}

// ---- coordinates ----------------------------------------------------------
const BINOM = [];
for (let n = 0; n <= 12; n++) {
  BINOM.push([]);
  for (let k = 0; k <= 12; k++) BINOM[n][k] = k === 0 || k === n ? 1 : (k > n ? 0 : BINOM[n - 1][k - 1] + BINOM[n - 1][k]);
}
function twistOf(co) {
  let t = 0;
  for (let i = 0; i < 7; i++) t += co[i] * POW3[i];
  return t;
}
function flipOf(eo) {
  let f = 0;
  for (let i = 0; i < 11; i++) f += eo[i] << i;
  return f;
}
function sliceOf(ep) {
  const pos = [];
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) pos.push(i);
  return BINOM[pos[0]][1] + BINOM[pos[1]][2] + BINOM[pos[2]][3] + BINOM[pos[3]][4];
}
function permRank(p) {
  let rank = 0;
  for (let i = 0; i < p.length; i++) {
    let smaller = 0;
    for (let j = i + 1; j < p.length; j++) if (p[j] < p[i]) smaller++;
    rank += smaller * FACT[p.length - 1 - i];
  }
  return rank;
}
function permFromRank(rank, n) {
  const rest = [];
  for (let i = 0; i < n; i++) rest.push(i);
  const p = [];
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const idx = (rank / f) | 0;
    rank %= f;
    p.push(rest.splice(idx, 1)[0]);
  }
  return p;
}

// Coordinate move tables.
const twistMove = new Int32Array(2187 * 18);
const flipMove = new Int32Array(2048 * 18);
const sliceMove = new Int32Array(495 * 18);
const cornerMove = new Int32Array(40320 * 18);
const edgeMove = new Int32Array(40320 * 18);
const slicePermMove = new Int32Array(24 * 18);
function buildCoordTables() {
  for (let t = 0; t < 2187; t++) {
    const co = new Int8Array(8);
    let sum = 0;
    for (let i = 0; i < 7; i++) { co[i] = ((t / POW3[i]) | 0) % 3; sum += co[i]; }
    co[7] = (3 - (sum % 3)) % 3;
    for (let m = 0; m < 18; m++) {
      const nco = new Int8Array(8);
      for (let i = 0; i < 8; i++) nco[i] = (co[cpM[m][i]] + coM[m][i]) % 3;
      twistMove[t * 18 + m] = twistOf(nco);
    }
  }
  for (let f = 0; f < 2048; f++) {
    const eo = new Int8Array(12);
    let sum = 0;
    for (let i = 0; i < 11; i++) { eo[i] = (f >> i) & 1; sum += eo[i]; }
    eo[11] = sum & 1;
    for (let m = 0; m < 18; m++) {
      const neo = new Int8Array(12);
      for (let i = 0; i < 12; i++) neo[i] = (eo[epM[m][i]] + eoM[m][i]) & 1;
      flipMove[f * 18 + m] = flipOf(neo);
    }
  }
  for (let s = 0; s < 495; s++) {
    let rank = s;
    const pos = [];
    for (let k = 4; k >= 1; k--) {
      let p = k - 1;
      while (BINOM[p + 1][k] <= rank) p++;
      pos.unshift(p);
      rank -= BINOM[p][k];
    }
    const ep = new Int8Array(12);
    let sliceCubie = 8;
    let udCubie = 0;
    for (let i = 0; i < 12; i++) ep[i] = pos.includes(i) ? sliceCubie++ : udCubie++;
    for (let m = 0; m < 18; m++) {
      const nep = new Int8Array(12);
      for (let i = 0; i < 12; i++) nep[i] = ep[epM[m][i]];
      sliceMove[s * 18 + m] = sliceOf(nep);
    }
  }
  for (let r = 0; r < 40320; r++) {
    const cp = permFromRank(r, 8);
    const ep = permFromRank(r, 8);
    for (const m of PHASE2_MOVES) {
      const ncp = cp.map((_, i) => cp[cpM[m][i]]);
      cornerMove[r * 18 + m] = permRank(ncp);
      const full = ep.concat([8, 9, 10, 11]);
      const nep = full.map((_, i) => full[epM[m][i]]);
      edgeMove[r * 18 + m] = permRank(nep.slice(0, 8));
    }
  }
  for (let r = 0; r < 24; r++) {
    const sp = permFromRank(r, 4).map((v) => v + 8);
    const full = [0, 1, 2, 3, 4, 5, 6, 7].concat(sp);
    for (const m of PHASE2_MOVES) {
      const nep = full.map((_, i) => full[epM[m][i]]);
      slicePermMove[r * 18 + m] = permRank(nep.slice(8).map((v) => v - 8));
    }
  }
}

// ---- pruning tables (breadth-first from the goal) -------------------------
function bfs(size, start, expand) {
  const dist = new Int8Array(size).fill(-1);
  const queue = new Int32Array(size);
  let head = 0;
  let tail = 0;
  dist[start] = 0;
  queue[tail++] = start;
  while (head < tail) {
    const cur = queue[head++];
    const d = dist[cur] + 1;
    expand(cur, (next) => {
      if (dist[next] < 0) {
        dist[next] = d;
        queue[tail++] = next;
      }
    });
  }
  return dist;
}
let pruneTS;
let pruneFS;
let pruneCS;
let pruneES;
function buildPruning() {
  pruneTS = bfs(2187 * 495, SLICE_GOAL, (cur, emit) => {
    const twist = (cur / 495) | 0;
    const slice = cur % 495;
    for (let m = 0; m < 18; m++) emit(twistMove[twist * 18 + m] * 495 + sliceMove[slice * 18 + m]);
  });
  pruneFS = bfs(2048 * 495, SLICE_GOAL, (cur, emit) => {
    const flip = (cur / 495) | 0;
    const slice = cur % 495;
    for (let m = 0; m < 18; m++) emit(flipMove[flip * 18 + m] * 495 + sliceMove[slice * 18 + m]);
  });
  pruneCS = bfs(40320 * 24, 0, (cur, emit) => {
    const corner = (cur / 24) | 0;
    const sp = cur % 24;
    for (const m of PHASE2_MOVES) emit(cornerMove[corner * 18 + m] * 24 + slicePermMove[sp * 18 + m]);
  });
  pruneES = bfs(40320 * 24, 0, (cur, emit) => {
    const edge = (cur / 24) | 0;
    const sp = cur % 24;
    for (const m of PHASE2_MOVES) emit(edgeMove[edge * 18 + m] * 24 + slicePermMove[sp * 18 + m]);
  });
}

// ---- search ---------------------------------------------------------------
let nodes = 0;
let nodeBudget = 0;
let best = null;
const phase1Moves = [];
const phase2Moves = [];

function moveAllowed(m, prevFace) {
  if (prevFace < 0) return true;
  const face = (m / 3) | 0;
  if (face === prevFace) return false;
  if (face % 3 === prevFace % 3 && face < prevFace) return false;
  return true;
}
function dfs2(depth, corner, edge, sp, prevFace, limit) {
  if (corner === 0 && edge === 0 && sp === 0) return true;
  const h = Math.max(pruneCS[corner * 24 + sp], pruneES[edge * 24 + sp]);
  if (depth + h > limit) return false;
  for (const m of PHASE2_MOVES) {
    if (!moveAllowed(m, prevFace)) continue;
    nodes++;
    if (nodes > nodeBudget) return false;
    phase2Moves.push(m);
    if (dfs2(depth + 1, cornerMove[corner * 18 + m], edgeMove[edge * 18 + m], slicePermMove[sp * 18 + m], (m / 3) | 0, limit)) return true;
    phase2Moves.pop();
    if (nodes > nodeBudget) return false;
  }
  return false;
}
function tryPhase2(st, depth1) {
  const corner = permRank(Array.from(st.cp));
  const edge = permRank(Array.from(st.ep.slice(0, 8)));
  const sp = permRank(Array.from(st.ep.slice(8)).map((v) => v - 8));
  const lb = Math.max(pruneCS[corner * 24 + sp], pruneES[edge * 24 + sp]);
  const maxLen2 = best === null ? 25 : best.length - 1 - depth1;
  if (lb > maxLen2) return;
  for (let limit = lb; limit <= maxLen2; limit++) {
    phase2Moves.length = 0;
    if (dfs2(0, corner, edge, sp, -1, limit)) {
      best = phase1Moves.concat(phase2Moves);
      return;
    }
    if (nodes > nodeBudget) return;
  }
}
function dfs1(st, depth, twist, flip, slice, prevFace, d1Limit) {
  nodes++;
  if (nodes > nodeBudget) return;
  if (twist === 0 && flip === 0 && slice === SLICE_GOAL) {
    tryPhase2(st, depth);
    return;
  }
  if (depth === d1Limit) return;
  const h = Math.max(pruneTS[twist * 495 + slice], pruneFS[flip * 495 + slice]);
  if (depth + h > d1Limit) return;
  if (best !== null && depth + h >= best.length) return;
  const candidates = [];
  for (let m = 0; m < 18; m++) {
    if (!moveAllowed(m, prevFace)) continue;
    const nt = twistMove[twist * 18 + m];
    const nf = flipMove[flip * 18 + m];
    const ns = sliceMove[slice * 18 + m];
    const nh = Math.max(pruneTS[nt * 495 + ns], pruneFS[nf * 495 + ns]);
    if (depth + 1 + nh > d1Limit) continue;
    if (best !== null && depth + 1 + nh >= best.length) continue;
    candidates.push([nh, m, nt, nf, ns]);
  }
  candidates.sort((a, b) => a[0] - b[0]);
  for (const [, m, nt, nf, ns] of candidates) {
    saveState(st, depth);
    applyMove(st, m);
    phase1Moves.push(m);
    dfs1(st, depth + 1, nt, nf, ns, (m / 3) | 0, d1Limit);
    phase1Moves.pop();
    restoreState(st, depth);
    if (nodes > nodeBudget) return;
  }
}
function solveCubie(st, budget) {
  nodes = 0;
  nodeBudget = budget;
  best = null;
  phase1Moves.length = 0;
  const twist = twistOf(st.co);
  const flip = flipOf(st.eo);
  const slice = sliceOf(st.ep);
  const h0 = Math.max(pruneTS[twist * 495 + slice], pruneFS[flip * 495 + slice]);
  for (let d1 = h0; d1 <= 12; d1++) {
    dfs1(st, 0, twist, flip, slice, -1, d1);
    if (nodes > nodeBudget) break;
    if (best !== null && d1 >= best.length) break;
  }
  return best;
}
function moveName(m) {
  const face = (m / 3) | 0;
  const power = (m % 3) + 1;
  return FACES[face] + (power === 2 ? '2' : power === 3 ? "'" : '');
}
function invertCubie(st) {
  const cp = new Int8Array(8);
  const co = new Int8Array(8);
  const ep = new Int8Array(12);
  const eo = new Int8Array(12);
  for (let i = 0; i < 8; i++) {
    cp[st.cp[i]] = i;
    co[st.cp[i]] = (3 - st.co[i]) % 3;
  }
  for (let i = 0; i < 12; i++) {
    ep[st.ep[i]] = i;
    eo[st.ep[i]] = st.eo[i];
  }
  return { cp, co, ep, eo };
}
function invertMoves(moves) {
  return moves.slice().reverse().map((m) => {
    const face = (m / 3) | 0;
    const power = (m % 3) + 1;
    return face * 3 + (4 - power - 1);
  });
}
function solveFacelets(text, budget) {
  const colors = new Int8Array(54);
  for (let i = 0; i < 54; i++) colors[i] = FACES.indexOf(text[i]);
  const st = extractCubies(colors);
  const forward = solveCubie(st, budget);
  const inverseRaw = solveCubie(invertCubie(st), budget);
  const inverse = inverseRaw === null ? null : invertMoves(inverseRaw);
  let solution = forward;
  if (inverse !== null && (solution === null || inverse.length < solution.length)) solution = inverse;
  if (solution === null) return '';
  return solution.map(moveName).join(' ');
}

// ---- main -----------------------------------------------------------------
buildCoordTables();
buildPruning();
const inputDir = process.env.MAKEFUN_INPUT_DIR || '/input';
const outputDir = process.env.MAKEFUN_OUTPUT_DIR || '/output';
const ids = readdirSync(inputDir).filter((name) => /^i\d+$/.test(name)).sort();
const NODE_BUDGET = 800000;
for (const id of ids) {
  const text = readFileSync(join(inputDir, id, 'cube.txt'), 'utf8').trim();
  const answer = solveFacelets(text, NODE_BUDGET);
  mkdirSync(join(outputDir, id), { recursive: true });
  writeFileSync(join(outputDir, id, 'solution.txt'), answer.length ? answer + '\n' : '');
}
