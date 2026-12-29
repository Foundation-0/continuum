// Shared by the circuit, matrix and surface benches: small exact linear algebra and a few drawing helpers.
export const still = () => !!globalThis.matchMedia?.("(prefers-reduced-motion: reduce)").matches;
// Ease a towards b. With reduced motion it arrives at once.
export const glide = (a, b, dt, k = 6) => (still() || Math.abs(a - b) < 1e-4 ? b : a + (b - a) * (1 - Math.exp(-k * dt)));
// Move a slider from inside draw(): wait until the frame is over.
export const later = (s, id, v) => { s[id] = v; queueMicrotask(() => s.set(id, v)); };
export function random(seed = 1) { let a = seed >>> 0; return () => { a = (a + 0x6d2b79f5) | 0; let t = Math.imul(a ^ (a >>> 15), 1 | a); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; }; }
export const gauss = (r = Math.random) => Math.sqrt(-2 * Math.log(1 - r())) * Math.cos(2 * Math.PI * r());
export function solve(A, b) {
  const n = b.length, M = A.map((r, i) => [...r, b[i]]);
  for (let k = 0; k < n; k++) {
    let p = k; for (let i = k + 1; i < n; i++) if (Math.abs(M[i][k]) > Math.abs(M[p][k])) p = i; [M[k], M[p]] = [M[p], M[k]];
    for (let i = 0; i < n; i++) if (i !== k) { const f = M[i][k] / M[k][k]; if (f) for (let j = k; j <= n; j++) M[i][j] -= f * M[k][j]; }
  }
  return M.map((r, i) => r[n] / r[i]);
}
export const invert = (A) => { const n = A.length, cols = A.map((_, j) => solve(A, A.map((_, i) => +(i === j)))); return A.map((_, i) => cols.map((c) => c[i])); };
export function laplacian(n, edges, w) { const L = Array.from({ length: n }, () => Array(n).fill(0)); edges.forEach(([a, b], e) => { L[a][a] += w[e]; L[b][b] += w[e]; L[a][b] -= w[e]; L[b][a] -= w[e]; }); return L; }
// Inverse of the Laplacian with the last node grounded, padded back to n × n.
export function green(n, edges, w) { const K = invert(laplacian(n, edges, w).slice(0, -1).map((r) => r.slice(0, -1))); return [...K.map((r) => [...r, 0]), Array(n).fill(0)]; }
export const reff = (K, a, b) => K[a][a] + K[b][b] - 2 * K[a][b];
export function cholesky(A) { const n = A.length, L = A.map((r) => r.map(() => 0)); for (let i = 0; i < n; i++) for (let j = 0; j <= i; j++) { let q = A[i][j]; for (let k = 0; k < j; k++) q -= L[i][k] * L[j][k]; L[i][j] = i === j ? Math.sqrt(Math.max(0, q)) : L[j][j] > 1e-12 ? q / L[j][j] : 0; } return L; }
// Eigenvalues (ascending) and unit eigenvectors of a small symmetric matrix, by Jacobi turns.
export function eigSym(A) {
  const n = A.length, M = A.map((r) => [...r]), V = A.map((r, i) => r.map((_, j) => +(i === j)));
  for (let sweep = 0; sweep < 14; sweep++) for (let p = 0; p < n; p++) for (let q = p + 1; q < n; q++) {
    if (Math.abs(M[p][q]) < 1e-15) continue; const t = 0.5 * Math.atan2(2 * M[p][q], M[q][q] - M[p][p]), c = Math.cos(t), d = Math.sin(t);
    for (let k = 0; k < n; k++) { const x = M[k][p], y = M[k][q]; M[k][p] = c * x - d * y; M[k][q] = d * x + c * y; }
    for (let k = 0; k < n; k++) { const x = M[p][k], y = M[q][k]; M[p][k] = c * x - d * y; M[q][k] = d * x + c * y; }
    for (let k = 0; k < n; k++) { const x = V[k][p], y = V[k][q]; V[k][p] = c * x - d * y; V[k][q] = d * x + c * y; }
  }
  return M.map((r, i) => ({ value: r[i], vector: V.map((v) => v[i]) })).sort((a, b) => a.value - b.value);
}
// Lights travelling along a segment: `gone` is the distance already covered, in pixels.
export function current(g, [x0, y0], [x1, y1], gone, hue, strength, r = 8, gap = 20) {
  const L = Math.hypot(x1 - x0, y1 - y0); if (strength <= 0.01) return;
  for (let d = ((gone % gap) + gap) % gap; d < L; d += gap) g.glow(x0 + ((x1 - x0) * d) / L, y0 + ((y1 - y0) * d) / L, r, hue, strength);
}
// A soft light along a line.
export function beam(g, a, b, hue, strength, width = 12) { const { ctx } = g; ctx.save(); ctx.globalCompositeOperation = "lighter"; for (let k = 1; k <= 9; k++) g.line([a, b], g.phase(hue, g.clamp(strength) * (0.03 + 0.012 * (9 - k))), (width * k) / 9); ctx.restore(); }
// Wire surface z = f(x, y) over [-1,1]², faint lines whose colour shows above (amber) or below (pink) zero.
export function sheet(g, P, f, n = 14, alpha = 0.5) {
  const at = (i, j) => { const x = (2 * i) / n - 1, y = (2 * j) / n - 1, z = f(x, y); return [P([x, z, y]), z]; }, grid = [];
  for (let i = 0; i <= n; i++) { grid.push([]); for (let j = 0; j <= n; j++) grid[i].push(at(i, j)); }
  const cells = []; for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) { const q = [grid[i][j], grid[i + 1][j], grid[i + 1][j + 1], grid[i][j + 1]]; cells.push([q.reduce((a, c) => a + c[0][2], 0), q]); }
  cells.sort((a, b) => a[0] - b[0]);
  for (const [, q] of cells) { const z = q.reduce((a, c) => a + c[1], 0) / 4, pts = q.map((c) => c[0]), hue = z >= -1e-9 ? 0.02 : 0.25, k = Math.min(1, Math.abs(z) * 1.3); g.fill(pts, `rgba(13,11,22,.5)`); g.fill(pts, g.phase(hue, 0.05 + 0.24 * k)); g.line(pts, g.phase(hue, alpha * (0.35 + 0.65 * k)), 0.8, true); }
}
