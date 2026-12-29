// The mathematics behind the pictures, kept free of the DOM and of WebGL so
// test/math.test.mjs can check it against facts that do not come from here.

export const PHI = (1 + Math.sqrt(5)) / 2;
const TAU = 2 * Math.PI;

export function rng(seed = 1) {
  let a = seed >>> 0;
  return () => { a = (a + 0x6d2b79f5) | 0; let t = Math.imul(a ^ (a >>> 15), 1 | a); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
}
export const gauss = (r) => Math.sqrt(-2 * Math.log(1 - r())) * Math.cos(TAU * r());

/* ---------- Sampling: what a net can and cannot see ---------- */

// The frequency an N-point net reports for a wave of frequency k.
export function aliasOf(k, N) { const r = ((k % N) + N) % N; return r > N / 2 ? r - N : r; }

/* ---------- Networks: remove a junction, keep every outside measurement ---------- */

export function laplacian(n, edges) {
  const L = Array.from({ length: n }, () => new Float64Array(n));
  for (const [i, j, c] of edges) { L[i][i] += c; L[j][j] += c; L[i][j] -= c; L[j][i] -= c; }
  return L;
}
// One step of the Schur complement: eliminate junction k.
export function eliminate(edges, k) {
  const g = new Map(), star = []; const key = (i, j) => (i < j ? `${i},${j}` : `${j},${i}`);
  for (const [i, j, c] of edges) {
    if (i === k || j === k) star.push([i === k ? j : i, c]); else g.set(key(i, j), (g.get(key(i, j)) || 0) + c);
  }
  const s = star.reduce((a, [, c]) => a + c, 0);
  for (let a = 0; a < star.length; a++) for (let b = a + 1; b < star.length; b++) {
    const [i, ci] = star[a], [j, cj] = star[b], e = key(i, j); g.set(e, (g.get(e) || 0) + (ci * cj) / s);
  }
  return [...g].map(([e, c]) => [...e.split(",").map(Number), c]);
}
export function solve(M, b) {
  const n = b.length, A = M.map((r, i) => [...r, b[i]]);
  for (let c = 0; c < n; c++) {
    let p = c; for (let r = c + 1; r < n; r++) if (Math.abs(A[r][c]) > Math.abs(A[p][c])) p = r;
    [A[c], A[p]] = [A[p], A[c]];
    for (let r = 0; r < n; r++) if (r !== c) { const f = A[r][c] / A[c][c]; if (f) for (let k = c; k <= n; k++) A[r][k] -= f * A[c][k]; }
  }
  return A.map((r, i) => r[n] / r[i]);
}
// Voltages when one unit of current enters at s and leaves at t; also the resistance between them.
export function flow(edges, s, t) {
  const live = [...new Set(edges.flatMap(([i, j]) => [i, j]))].sort((a, b) => a - b), at = new Map(live.map((v, i) => [v, i]));
  const L = laplacian(live.length, edges.map(([i, j, c]) => [at.get(i), at.get(j), c]));
  const keep = live.map((_, i) => i).filter((i) => i !== at.get(t));
  const x = solve(keep.map((i) => keep.map((j) => L[i][j])), keep.map((i) => (i === at.get(s) ? 1 : 0)));
  const V = new Map([[t, 0]]); keep.forEach((i, k) => V.set(live[i], x[k]));
  return { V, R: V.get(s), currents: edges.map(([i, j, c]) => c * (V.get(i) - V.get(j))) };
}

/* ---------- Roundness: icosians, E8 and the Leech lattice ---------- */

// The 120 icosians: vertices of the 600-cell, on the unit sphere of R^4.
export function icosians() {
  const out = [], h = 0.5;
  for (let i = 0; i < 4; i++) for (const s of [1, -1]) { const v = [0, 0, 0, 0]; v[i] = s; out.push(v); }
  for (let m = 0; m < 16; m++) out.push([0, 1, 2, 3].map((i) => (m >> i & 1 ? -h : h)));
  const even = [];
  const go = (p, rest) => { if (!rest.length) { let inv = 0; for (let i = 0; i < 4; i++) for (let j = i + 1; j < 4; j++) if (p[i] > p[j]) inv++; if (inv % 2 === 0) even.push(p); } rest.forEach((x, i) => go([...p, x], rest.filter((_, j) => j !== i))); };
  go([], [0, 1, 2, 3]);
  const base = [PHI / 2, 0.5, 1 / (2 * PHI), 0];
  for (const p of even) for (let m = 0; m < 8; m++) { const v = [0, 0, 0, 0]; for (let i = 0; i < 4; i++) v[p[i]] = base[i] * (i < 3 && m >> i & 1 ? -1 : 1); out.push(v); }
  return out;
}
const dot = (a, b) => a.reduce((s, x, i) => s + x * b[i], 0);
export function cell600() {
  const V = icosians(), E = [];
  for (let i = 0; i < V.length; i++) for (let j = i + 1; j < V.length; j++) if (Math.abs(dot(V[i], V[j]) - PHI / 2) < 1e-9) E.push([i, j]);
  return { V, E };
}
// The 240 roots of E8 seen in R^4: the 120 icosians and a second copy smaller by the golden ratio.
// A number a + b√5 counts as a + b in the E8 inner product.
export function e8() {
  const U = icosians(), q5 = Math.sqrt(5);
  const V = [...U, ...U.map((v) => v.map((x) => -x / PHI))];
  const split = (x) => { // x = a + b√5 with a, b multiples of 1/4: recover (a, b)
    let best = [9, 0, 0]; for (let b = -8; b <= 8; b++) { const a = x - (b * q5) / 4, r = Math.round(a * 4) / 4, e = Math.abs(a - r); if (e < best[0] - 1e-9) best = [e, r, b / 4]; } return [best[1], best[2]]; };
  const sp = V.map((v) => v.map(split));
  const ip = (p, q) => { let s = 0; for (let i = 0; i < 4; i++) { const [a, b] = p[i], [c, d] = q[i]; s += a * c + 5 * b * d + a * d + b * c; } return s; };
  const E = [];
  for (let i = 0; i < 240; i++) for (let j = i + 1; j < 240; j++) if (Math.abs(ip(sp[i], sp[j]) - 0.5) < 1e-9) E.push([i, j]);
  return { V, E };
}
// Extended binary Golay code from the quadratic residues mod 23.
export function golay() {
  const qr = new Set([...Array(22)].map((_, i) => ((i + 1) * (i + 1)) % 23)), rows = [];
  for (let s = 0; s < 23; s++) { let w = 0; for (let i = 0; i < 23; i++) if (!qr.has(((i - s) % 23 + 23) % 23)) w |= 1 << i; rows.push(w); }
  const pop = (w) => { let c = 0; while (w) { w &= w - 1; c++; } return c; };
  rows.push(0x7fffff); // the all-ones word
  const basis = []; for (let r of rows) { r |= (pop(r) & 1) << 23; for (const b of basis) r = Math.min(r >>> 0, (r ^ b) >>> 0); if (r) basis.push(r); }
  let words = [0]; for (const b of basis) words = words.concat(words.map((w) => (w ^ b) >>> 0));
  return { words, pop };
}
// All 196,560 shortest vectors of the Leech lattice (scaled so |v|² = 32), as a flat Int8Array of 24-vectors.
export function leech() {
  const { words, pop } = golay(), out = new Int8Array(196560 * 24); let n = 0;
  for (let i = 0; i < 24; i++) for (let j = i + 1; j < 24; j++) for (let m = 0; m < 4; m++) { out[24 * n + i] = m & 1 ? -4 : 4; out[24 * n + j] = m & 2 ? -4 : 4; n++; }
  for (const w of words) if (pop(w) === 8) {
    const at = []; for (let i = 0; i < 24; i++) if (w >>> i & 1) at.push(i);
    for (let m = 0; m < 256; m++) if (pop(m) % 2 === 0) { at.forEach((i, k) => { out[24 * n + i] = m >> k & 1 ? -2 : 2; }); n++; }
  }
  for (const w of words) for (let i = 0; i < 24; i++) {
    for (let k = 0; k < 24; k++) { const s = w >>> k & 1 ? -1 : 1; out[24 * n + k] = s * (k === i ? -3 : 1); } n++;
  }
  return { data: out, n };
}
// Shadow of R^24 on R^4 along two eigenplanes of the order-23 symmetry of the Golay code.
export function shadow23(k1 = 1, k2 = 5) {
  const s = Math.sqrt(2 / 23), M = [[], [], [], []];
  for (let j = 0; j < 23; j++) { M[0].push(s * Math.cos(TAU * k1 * j / 23)); M[1].push(s * Math.sin(TAU * k1 * j / 23)); M[2].push(s * Math.cos(TAU * k2 * j / 23)); M[3].push(s * Math.sin(TAU * k2 * j / 23)); }
  for (const r of M) r.push(0);
  return M;
}

/* ---------- Order that never repeats: a Penrose tiling as a slice of Z^5 ---------- */

// de Bruijn's five families of parallel lines. Each crossing of two lines is a
// tile; each region between lines is a corner of the tiling, labelled by five
// whole numbers. Returns edges as pairs of labels.
export function penrose(shift = [0.2, 0.2, 0.2, 0.2, 0.2], reach = 7) {
  const u = [0, 1, 2, 3, 4].map((k) => [Math.cos(TAU * k / 5), Math.sin(TAU * k / 5)]), edges = new Map(), corners = new Map();
  const lines = Math.ceil(reach) + 1; let tiles = 0;
  for (let a = 0; a < 5; a++) for (let b = a + 1; b < 5; b++) {
    const det = u[a][0] * u[b][1] - u[a][1] * u[b][0];
    for (let p = -lines; p <= lines; p++) for (let q = -lines; q <= lines; q++) {
      const ca = p - shift[a], cb = q - shift[b], x = (ca * u[b][1] - cb * u[a][1]) / det, y = (cb * u[a][0] - ca * u[b][0]) / det;
      if (x * x + y * y > reach * reach) continue;
      const k = u.map(([cx, cy], i) => (i === a ? p : i === b ? q : Math.ceil(x * cx + y * cy + shift[i]))); tiles++;
      const at = (da, db) => { const v = [...k]; v[a] += da; v[b] += db; corners.set(v.join(), v); return v; };
      const c = [at(0, 0), at(1, 0), at(1, 1), at(0, 1)];
      for (let i = 0; i < 4; i++) { const m = c[i], n = c[(i + 1) % 4], id = [m.join(), n.join()].sort().join("|"); edges.set(id, [m, n]); }
    }
  }
  return { edges: [...edges.values()], corners: [...corners.values()], tiles };
}
// A label in Z^5 -> its place in the tiling (first two numbers) and in the hidden plane (last two).
export function split5(n) {
  const out = [0, 0, 0, 0];
  for (let k = 0; k < 5; k++) { out[0] += n[k] * Math.cos(TAU * k / 5); out[1] += n[k] * Math.sin(TAU * k / 5); out[2] += n[k] * Math.cos(2 * TAU * k / 5); out[3] += n[k] * Math.sin(2 * TAU * k / 5); }
  return out;
}

/* ---------- Two slits ---------- */

export function visibility(gamma) { const g = gamma * gamma; return { V: (1 - g) / (1 + g), D: (2 * gamma) / (1 + g) }; }
export function slitIntensity(y, { d, k, L, V }) {
  const r1 = Math.hypot(L, y - d / 2), r2 = Math.hypot(L, y + d / 2);
  return 1 / r1 + 1 / r2 + (2 * V * Math.cos(k * (r1 - r2))) / Math.sqrt(r1 * r2);
}

/* ---------- Clocks that listen to each other (the textbook Kuramoto model) ---------- */

// Coupling at which a crowd with a bell curve of natural speeds (width sigma) begins to agree.
export const syncThreshold = (sigma) => (2 * sigma * Math.sqrt(2 * Math.PI)) / Math.PI;

/* ---------- Spreading that makes stripes ---------- */

export const TURING = { J: [[2, 1], [-7, -3]], threshold: 2 + Math.sqrt(7) / 2 };
export function growth(q, rho) { // fastest growth rate of a ripple with squared wavenumber q
  const T = -1 - (1 + rho) * q, D = rho * q * q - (2 * rho - 3) * q + 1, disc = T * T - 4 * D;
  return disc < 0 ? T / 2 : (T + Math.sqrt(disc)) / 2;
}

/* ---------- The edge of a computer's numbers ---------- */

// M = [[19,0,b],[0,19,b],[b,b,c]]. Its last pivot is c − 2b²/19. Compare the pivot a
// computer finds with the exact sign, on a patch of (b, c) `zoom` doublings wide of the finest one.
export function cliffPatch(size, zoom) {
  const B0 = 1024 * 2 ** 42, C0 = Math.round(((2 * 1024 * 1024) / 19) * 2 ** 36), step = 2 ** zoom, out = new Float64Array(size * size), wrong = new Uint8Array(size * size);
  let bad = 0, near = 0; const half = size >> 1, r19 = Math.sqrt(19), unit = 2 ** -36 * step;
  for (let j = 0; j < size; j++) {
    const Bn = B0 + (j - half) * step, b = Bn / 2 ** 42, twoB2 = 2n * BigInt(Bn) * BigInt(Bn), l = b / r19, ll = l * l;
    for (let i = 0; i < size; i++) {
      const Cn = C0 + (i - half) * step, c = Cn / 2 ** 36, pivot = c - ll - ll, exact = 19n * BigInt(Cn) * (1n << 48n) - twoB2, k = j * size + i;
      out[k] = pivot / unit; const w = exact > 0n !== pivot > 0; if (w) { wrong[k] = 1; bad++; } near++;
    }
  }
  return { height: out, wrong, bad, share: bad / near };
}

/* ---------- Islands: which guesses about a quantum particle are possible ---------- */

// H = p² + x² + x⁴. Given a guessed energy E and mean square position m, the
// other averages follow; a guess survives depth K if every square averages to at least 0.
export function survives(E, m, K) {
  const M = [1, m]; // M[r] = <x^{2r}>
  for (let s = 2; s <= K; s++) { const t = 2 * s - 3; M[s] = (4 * t * E * M[s - 2] + (t > 1 ? t * (t - 1) * (t - 2) * M[s - 3] : 0) - 4 * (t + 1) * M[s - 1]) / (4 * (t + 2)); }
  for (const parity of [0, 1]) {
    const idx = []; for (let i = parity; i <= K; i += 2) idx.push(i);
    const n = idx.length, A = idx.map((i) => idx.map((j) => M[(i + j) / 2]));
    for (let c = 0; c < n; c++) { if (!(A[c][c] > 0)) return false; for (let r = c + 1; r < n; r++) { const f = A[r][c] / A[c][c]; for (let k = c; k < n; k++) A[r][k] -= f * A[c][k]; } }
  }
  return true;
}
export const ISLAND = { E: 1.39235164, m: 0.30581365 };
// The smallest window (E0, E1, m0, m1) that frames the surviving guesses at depth K.
export function islandWindow(K, n = 48) {
  let w = [0, 17 / 12, 0, 0.7];
  for (let pass = 0; pass < 12; pass++) {
    let b = [Infinity, -Infinity, Infinity, -Infinity];
    for (let i = 0; i <= n; i++) for (let j = 0; j <= n; j++) {
      const E = w[0] + ((w[1] - w[0]) * i) / n, m = w[2] + ((w[3] - w[2]) * j) / n;
      if (survives(E, m, K)) b = [Math.min(b[0], E), Math.max(b[1], E), Math.min(b[2], m), Math.max(b[3], m)];
    }
    if (b[0] === Infinity) b = [ISLAND.E, ISLAND.E, ISLAND.m, ISLAND.m];
    const px = Math.max((b[1] - b[0]) * 0.55, (w[1] - w[0]) * 0.07), py = Math.max((b[3] - b[2]) * 0.55, (w[3] - w[2]) * 0.07);
    const next = [Math.max(0, b[0] - px), Math.min(17 / 12, b[1] + px), Math.max(0, b[2] - py), Math.min(0.7, b[3] + py)];
    const shrunk = (next[1] - next[0]) / (w[1] - w[0]) < 0.9 || (next[3] - next[2]) / (w[3] - w[2]) < 0.9; w = next; if (!shrunk) break;
  }
  return w;
}

/* ---------- A black hole seen from outside ---------- */

// Size of the shadow, in units of the horizon radius: light passing closer than this falls in.
export const shadowRadius = (3 * Math.sqrt(3)) / 2;
