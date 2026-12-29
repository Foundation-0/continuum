// Shared by the g6 benches: seeded noise, a small raster painter, wrapped canvas
// text, and the crossing-light simulation of an inner horizon used by two of them.
export function rng(seed) { let a = seed >>> 0; return () => { a = (a + 0x6d2b79f5) | 0; let t = Math.imul(a ^ (a >>> 15), 1 | a); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; }; }
export const normal = (r) => Math.sqrt(-2 * Math.log(1 - r())) * Math.cos(2 * Math.PI * r());

// Paint a cols × rows image, one fn(i, j, out) per pixel with out = [r, g, b, a in 0..1], stretched into a box.
export function raster(g, s, key, x, y, w, h, cols, rows, fn, smooth = true) {
  let c = s[key]; if (!c || c.cv.width !== cols || c.cv.height !== rows) { const cv = document.createElement("canvas"); cv.width = cols; cv.height = rows; const q = cv.getContext("2d"); c = s[key] = { cv, q, im: q.createImageData(cols, rows) }; }
  if (fn) { const d = c.im.data, o = [0, 0, 0, 0]; for (let j = 0, k = 0; j < rows; j++) for (let i = 0; i < cols; i++, k += 4) { fn(i, j, o); d[k] = o[0]; d[k + 1] = o[1]; d[k + 2] = o[2]; d[k + 3] = 255 * Math.min(1, Math.max(0, o[3])); } c.q.putImageData(c.im, 0, 0); }
  g.ctx.imageSmoothingEnabled = smooth; g.ctx.imageSmoothingQuality = "high"; g.ctx.drawImage(c.cv, x, y, w, h);
}

// Text wrapped to a width; returns the y after the last line.
export function wrap(g, str, x, y, width, { size = 14, lead = 1.3, ...o } = {}) {
  g.text("", 0, 0, { size, ...o }); let line = "";
  for (const word of str.split(" ")) { const next = line ? `${line} ${word}` : word; if (line && g.ctx.measureText(next).width > width) { g.text(line, x, y, { size, ...o }); y += size * lead; line = word; } else line = next; }
  if (line) { g.text(line, x, y, { size, ...o }); y += size * lead; } return y;
}
const SUP = "⁰¹²³⁴⁵⁶⁷⁸⁹";
export const sup = (n) => String(n).replace("-", "⁻").replace(/\d/g, (d) => SUP[d]);
export const big = (x) => { const a = Math.abs(x); if (a === 0) return "0"; if (a >= 0.01 && a < 1e4) return a >= 100 ? x.toFixed(0) : a >= 10 ? x.toFixed(1) : x.toFixed(2); const e = Math.floor(Math.log10(a)); return `${(x / 10 ** e).toFixed(1)} × 10${sup(e)}`; };

// Metric function of the three walls. F = -f, fr = df/dr at fixed mass, w = strength of gravity.
export function wall(kind, r, m, { beta = 0.5, q2 = 0.9 } = {}) {
  if (kind === "gr") return { F: 2 * m / r - 1 - q2 / (r * r), fr: 2 * m / (r * r) - 2 * q2 / r ** 3, w: 1, psi: 2 * m / r ** 3 - q2 / r ** 4 };
  const H = 2 * m / r ** 3, b = 1 + beta * H, psi = kind === "log" ? -Math.expm1(-beta * H) / beta : H / b, w = kind === "log" ? Math.exp(-beta * H) : 1 / (b * b);
  return { F: r * r * psi - 1, fr: -2 * r * psi + 3 * r * H * w, w, psi };
}
export function innerHorizon(kind, m = 1, o) {
  let a = 0.05, b = a; while (b < 4 && !(wall(kind, a, m, o).F < 0 && wall(kind, b, m, o).F >= 0)) { a = b; b += 0.0005; }
  for (let i = 0; i < 60; i++) { const c = (a + b) / 2; if (wall(kind, c, m, o).F < 0) a = c; else b = c; }
  const { fr, w } = wall(kind, b, m, o); return { r: b, kappa: -fr / 2, w };
}
// Light falls in (v^-4) and leaks out (0.05) through a perfectly round hole; follow the mass along one outgoing ray.
// Same reduced field equations and data as the study's script, on a coarser grid. lam = strength of a contact push.
export function inflate({ kind = "gr", lam = 0, end = 48, dx = 0.1, dv = 0.05, beta = 0.5, q2 = 0.9, start = 12 } = {}) {
  const K0 = 0.05, P0 = 0.02, o = { beta, q2 }, ih = innerHorizon(kind, 1, o), L = (v) => v ** -4, M0 = (v) => 1 - v ** -3 / 3;
  let r0 = ih.r + 0.02, t = 5; const h = (start - 5) / 2000, slope = (r, v) => -wall(kind, r, M0(v), o).F / 2;
  for (let i = 0; i < 2000; i++) { const a = slope(r0, t), b = slope(r0 + h * a / 2, t + h / 2), c = slope(r0 + h * b / 2, t + h / 2); r0 += h * (a + 2 * b + 2 * c + slope(r0 + h * c, t + h)) / 6; t += h; }
  const n = Math.floor((1.3 * ih.kappa * (end - start) + 40) / dx) + 2, A = () => new Float64Array(n), jac = A(), st = [A(), A(), A(), A()], [r, m, p, out] = st;
  for (let i = 0; i < n; i++) { jac[i] = i ? Math.exp((i - n + 1) * dx) : 0; r[i] = r0 - P0 * jac[i]; m[i] = M0(start); p[i] = Math.log(P0); out[i] = K0; }
  const run = (f, y) => { y[0] = 0; let s = y[1] = f(1), last = s; for (let i = 2; i < n; i++) { const c = f(i); s += (last + c) / 2 * dx; y[i] = s; last = c; } return y; }, buf = A();
  for (let k = 0; k < 60; k++) { run((i) => K0 * wall(kind, r[i], m[i], o).F * jac[i] / (2 * P0), buf); for (let i = 0; i < n; i++) m[i] = M0(start) + buf[i]; }
  const a = A(), q = A(), W = A(), G = A(), flux = A();
  const rates = (v, y, d) => { const [R, M, lp, ou] = y;
    for (let i = 0; i < n; i++) { const { F, fr, w } = wall(kind, R[i], M[i], o); q[i] = F; G[i] = fr; W[i] = w; }
    run((i) => ou[i] * W[i] / R[i] * Math.exp(-lp[i]) * jac[i], a); for (let i = 0; i < n; i++) { a[i] = Math.exp(a[i]); q[i] /= 2 * a[i]; }
    const src = lam * L(v) * K0; if (lam) run((i) => src / R[i] ** 3 * q[i] * jac[i], flux);
    for (let i = 0; i < n; i++) { d[0][i] = -q[i]; d[1][i] = (L(v) + (lam ? flux[i] : 0)) * a[i]; d[2][i] = G[i] / (2 * a[i]); d[3][i] = lam ? src / R[i] ** 3 * Math.exp(lp[i]) : 0; } };
  const ks = [0, 1, 2, 3].map(() => [A(), A(), A(), A()]), tmp = [A(), A(), A(), A()], res = [], N = Math.round((end - start) / dv), e = n - 1;
  for (let k = 0; k <= N; k++) { const v = start + k * dv; rates(v, st, ks[0]);
    if (k % 5 === 0 || k === N) res.push({ v, m: m[e], mv: ks[0][1][e], tidal: 2 * L(v) * (2 * a[e]) ** 2 * W[e] / r[e] ** 2, push: lam * L(v) * K0 * a[e] / (r[e] ** 4 * Math.exp(p[e])), r: r[e] });
    if (k === N) break;
    for (const [j, c] of [[1, 0.5], [2, 0.5], [3, 1]]) { for (let b = 0; b < 4; b++) for (let i = 0; i < n; i++) tmp[b][i] = st[b][i] + c * dv * ks[j - 1][b][i]; rates(v + c * dv, tmp, ks[j]); }
    for (let b = 0; b < 4; b++) for (let i = 0; i < n; i++) st[b][i] += dv * (ks[0][b][i] + 2 * ks[1][b][i] + 2 * ks[2][b][i] + ks[3][b][i]) / 6; }
  return { ...ih, rows: res };
}
export const at = (rows, v, key) => { let i = 1; while (i < rows.length - 1 && rows[i].v < v) i++; const a = rows[i - 1], b = rows[i], u = Math.min(1, Math.max(0, (v - a.v) / (b.v - a.v))); return a[key] > 0 && b[key] > 0 ? Math.exp(Math.log(a[key]) * (1 - u) + Math.log(b[key]) * u) : a[key] * (1 - u) + b[key] * u; };
// 8.3e9 -> "8.3 billion": plain words for large factors.
export function words(x) { const n = [[1e18, " billion billion"], [1e15, " million billion"], [1e12, " thousand billion"], [1e9, " billion"], [1e6, " million"], [1e4, " thousand", 1e3]].find((k) => x >= k[0]); const v = n ? x / (n[2] || n[0]) : x; return `${v >= 10 ? v.toFixed(0) : v.toFixed(1)}${n ? n[1] : ""}`; }
