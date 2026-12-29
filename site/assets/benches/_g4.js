// Shared by several benches: textbook elimination in ordinary doubles and in whole numbers.

// Unpivoted Cholesky, exactly as a textbook writes it. ok is false at the first pivot that is not positive.
export function cholesky(A) {
  const n = A.length, L = A.map((r) => r.map(() => 0)), pivots = [];
  for (let j = 0; j < n; j++) {
    let p = A[j][j]; for (let k = 0; k < j; k++) p -= L[j][k] * L[j][k];
    pivots.push(p); if (!(p > 0)) return { ok: false, pivots, last: p, L };
    L[j][j] = Math.sqrt(p);
    for (let i = j + 1; i < n; i++) { let t = A[i][j]; for (let k = 0; k < j; k++) t -= L[i][k] * L[j][k]; L[i][j] = t / L[j][j]; }
  }
  return { ok: true, pivots, last: pivots[n - 1], L };
}
// Exact test on a symmetric whole-number (BigInt) matrix: every leading minor positive, by fraction-free elimination.
export function exactPositive(A) {
  const M = A.map((r) => r.slice()), n = M.length; let prev = 1n;
  for (let k = 0; k < n; k++) {
    if (M[k][k] <= 0n) return false;
    for (let i = k + 1; i < n; i++) for (let j = k + 1; j < n; j++) M[i][j] = (M[i][j] * M[k][k] - M[i][k] * M[k][j]) / prev;
    prev = M[k][k];
  }
  return true;
}
// Eigenvalues and vectors of a small symmetric matrix by Jacobi rotations. Vectors are rows of V.
export function jacobi(A0, sweeps = 12) {
  const n = A0.length, A = A0.map((r) => r.slice()), V = A.map((_, i) => A.map((_, j) => +(i === j)));
  for (let s = 0; s < sweeps; s++) for (let p = 0; p < n; p++) for (let q = p + 1; q < n; q++) {
    if (!A[p][q]) continue;
    const th = (A[q][q] - A[p][p]) / (2 * A[p][q]), t = (th < 0 ? -1 : 1) / (Math.abs(th) + Math.hypot(th, 1)), c = 1 / Math.hypot(t, 1), z = t * c;
    for (let k = 0; k < n; k++) { const x = A[k][p], y = A[k][q]; A[k][p] = c * x - z * y; A[k][q] = z * x + c * y; }
    for (let k = 0; k < n; k++) { const x = A[p][k], y = A[q][k]; A[p][k] = c * x - z * y; A[q][k] = z * x + c * y; }
    for (let k = 0; k < n; k++) { const x = V[p][k], y = V[q][k]; V[p][k] = c * x - z * y; V[q][k] = z * x + c * y; }
  }
  return { values: A.map((r, i) => r[i]), vectors: V };
}
export const minus = (s) => String(s).replace(/-/g, "\u2212");
export const sci = (x, d = 2) => { if (!x) return "0"; const [m, e] = x.toExponential(d).split("e"); return `${minus(m)} × 10${raise(+e)}`; };
// Reduced motion: show the settled picture at once.
export const still = () => typeof matchMedia === "function" && matchMedia("(prefers-reduced-motion: reduce)").matches;
const SUP = "\u2070\u00b9\u00b2\u00b3\u2074\u2075\u2076\u2077\u2078\u2079";
export const raise = (n) => String(n).replace(/\d/g, (d) => SUP[d]).replace("-", "\u207b");
// Move a slider from inside draw(). The control is refreshed just after the frame, so only one frame is ever queued.
export const glide = (s, id, v) => { s[id] = v; queueMicrotask(() => s.set(id, v)); };
