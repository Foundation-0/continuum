// Shared by the benches on lattices, polytopes and pi: a small software renderer
// (light accumulator, shaded meshes, contour lines), rotations, and the shell of the Leech lattice.
import { phaseRGB } from "../color.js";
import { leech, shadow23 } from "../math.js";

export const TAU = 2 * Math.PI, DEG = 180 / Math.PI;
export const still = () => typeof matchMedia !== "undefined" && matchMedia("(prefers-reduced-motion: reduce)").matches;
export const dot = (a, b) => { let s = 0; for (let i = 0; i < a.length; i++) s += a[i] * b[i]; return s; };
export const unit = (v) => { const n = Math.hypot(...v); return v.map((x) => x / n); };
export const ease = (u) => u * u * (3 - 2 * u);
// Make q perpendicular to the unit vectors in `to`, then unit length.
export const square = (q, ...to) => { q = [...q]; for (const p of to) { const c = dot(p, q); q = q.map((x, i) => x - c * p[i]); } return unit(q); };

/* The 196,560 shortest Leech vectors come in opposite pairs: keep one of each (98,280 × 24, squared length 32). */
let half = null;
export function leechHalf() {
  if (half) return half;
  const { data, n } = leech(); half = new Int8Array(98280 * 24);
  for (let i = 0, m = 0; i < n; i++) { let k = 0; while (!data[24 * i + k]) k++; if (data[24 * i + k] > 0) half.set(data.subarray(24 * i, 24 * i + 24), 24 * m++); }
  return half;
}
export function project(H, x, out) { // out[i] = <v_i, x>
  for (let i = 0, j = 0; i < out.length; i++, j += 24) {
    let s = 0; for (let k = 0; k < 24; k += 4) s += H[j + k] * x[k] + H[j + k + 1] * x[k + 1] + H[j + k + 2] * x[k + 2] + H[j + k + 3] * x[k + 3];
    out[i] = s;
  }
  return out;
}
export const plane23 = shadow23;

// Text with a dark edge, readable on top of a picture.
export function label(g, s, x, y, o = {}) { g.text(s, x, y, o); const c = g.ctx; c.save(); c.lineJoin = "round"; c.strokeStyle = "rgba(12,10,20,.85)"; c.lineWidth = 4; c.strokeText(s, x, y); c.restore(); g.text(s, x, y, o); }

// base with a raised exponent, then an optional tail; align left or right.
export function power(g, x, y, base, exp, { size = 14, color = g.dim, tail = "", align = "left", mono = false } = {}) {
  const c = g.ctx, m = (s, z) => { g.text(s, -999, -999, { size: z, mono }); return c.measureText(s).width; }, small = Math.max(13, size * 0.75), a = m(base, size), b = m(exp, small), t = tail ? m(tail, size) : 0; if (align === "right") x -= a + b + t + 1;
  label(g, base, x, y, { size, color, mono }); label(g, exp, x + a + 1, y - size * 0.4, { size: small, color, mono }); if (tail) label(g, tail, x + a + b + 1, y, { size, color, mono }); return a + b + t + 1; }

/* ---------- Pixels ---------- */
// Detail follows the machine: `time(work)` measures a drawing step and lowers the resolution if it is slow.
export function pace(top = 1.6, low = 0.8) { let k = Math.min(top, Math.max(1.3, globalThis.devicePixelRatio || 1)), avg = 6, wait = 20; return { get k() { return k; }, time(work) { const t = performance.now(); work(); avg += (performance.now() - t - avg) * 0.1; if (--wait < 0) { if (avg > 11 && k > low) { k = Math.max(low, k * 0.85); wait = 30; } else if (avg < 4.5 && k < top) { k = Math.min(top, k * 1.12); wait = 60; } } } }; }
const FILM = Float32Array.from({ length: 2048 }, (_, i) => 1 - Math.exp(-(i + 0.5) / 256)); // response of the film to light
export function sheet() {
  const c = document.createElement("canvas"), x = c.getContext("2d"), S = { c, W: 0, H: 0 };
  S.size = (W, H) => { W = Math.max(2, Math.round(W)); H = Math.max(2, Math.round(H)); if (W !== S.W || H !== S.H) { c.width = S.W = W; c.height = S.H = H; S.img = x.createImageData(W, H); S.sum = new Float32Array(W * H * 3); S.z = new Float32Array(W * H); } return S; };
  S.dark = () => S.sum.fill(0);
  S.add = (px, py, r, g, b) => { // one light, spread over four pixels
    const i = px | 0, j = py | 0; if (px < 0 || py < 0 || i >= S.W - 1 || j >= S.H - 1) return;
    const u = px - i, v = py - j, w = S.W, s = S.sum; let k = 3 * (j * w + i), a = (1 - u) * (1 - v); s[k] += r * a; s[k + 1] += g * a; s[k + 2] += b * a;
    a = u * (1 - v); s[k + 3] += r * a; s[k + 4] += g * a; s[k + 5] += b * a; k += 3 * w; a = (1 - u) * v; s[k] += r * a; s[k + 1] += g * a; s[k + 2] += b * a; a = u * v; s[k + 3] += r * a; s[k + 4] += g * a; s[k + 5] += b * a; };
  S.speck = (px, py, c, e) => { const i = px | 0, j = py | 0; if (i < 0 || j < 0 || i >= S.W || j >= S.H) return; const s = S.sum, k = 3 * (j * S.W + i); s[k] += c[0] * e; s[k + 1] += c[1] * e; s[k + 2] += c[2] * e; }; // the same in one pixel
  S.develop = (gain = 1) => { // sums of light to pixels, straight alpha
    const d = S.img.data, s = S.sum;
    for (let i = 0, k = 0; i < d.length; i += 4, k += 3) {
      if (s[k] + s[k + 1] + s[k + 2] < 0.004) { d[i + 3] = 0; continue; }
      const r = FILM[Math.min(2047, gain * s[k] * 256) | 0], g = FILM[Math.min(2047, gain * s[k + 1] * 256) | 0], b = FILM[Math.min(2047, gain * s[k + 2] * 256) | 0], m = r > g ? (r > b ? r : b) : g > b ? g : b;
      if (m < 0.004) { d[i + 3] = 0; continue; } d[i] = 255 * r / m; d[i + 1] = 255 * g / m; d[i + 2] = 255 * b / m; d[i + 3] = 255 * m;
    } x.putImageData(S.img, 0, 0); };
  S.wipe = () => { S.z.fill(-1e9); S.img.data.fill(0); };
  S.show = () => x.putImageData(S.img, 0, 0);
  // Shaded triangles with a depth buffer. P: screen x, y, depth per vertex; N: rotated normals; V: one value per vertex.
  S.mesh = (P, N, V, T, shade, cull = false) => {
    const { W, H, z } = S, d = S.img.data, o = [0, 0, 0, 0];
    for (let t = 0; t < T.length; t += 3) {
      const A = T[t], B = T[t + 1], C = T[t + 2], ax = P[3 * A], ay = P[3 * A + 1], bx = P[3 * B], by = P[3 * B + 1], cx = P[3 * C], cy = P[3 * C + 1];
      const area = (bx - ax) * (cy - ay) - (by - ay) * (cx - ax); if (!area) continue; const N0 = N[3 * A + 2], N1 = N[3 * B + 2], N2 = N[3 * C + 2]; if (cull && N0 < -0.2 && N1 < -0.2 && N2 < -0.2) continue;
      const x0 = Math.max(0, Math.ceil(Math.min(ax, bx, cx) - 0.02)), x1 = Math.min(W - 1, Math.floor(Math.max(ax, bx, cx) + 0.02)), y0 = Math.max(0, Math.ceil(Math.min(ay, by, cy) - 0.02)), y1 = Math.min(H - 1, Math.floor(Math.max(ay, by, cy) + 0.02)); if (x0 > x1 || y0 > y1) continue;
      const ux = (by - cy) / area, uy = (cx - bx) / area, u0 = (bx * cy - by * cx) / area, vx = (cy - ay) / area, vy = (ax - cx) / area, v0 = (cx * ay - cy * ax) / area, Za = P[3 * A + 2], Zb = P[3 * B + 2], Zc = P[3 * C + 2], X0 = N[3 * A], X1 = N[3 * B], X2 = N[3 * C], Y0 = N[3 * A + 1], Y1 = N[3 * B + 1], Y2 = N[3 * C + 1], Va = V ? V[A] : 0, Vb = V ? V[B] : 0, Vc = V ? V[C] : 0;
      for (let y = y0; y <= y1; y++) { let u = u0 + uy * y + ux * x0, v = v0 + vy * y + vx * x0; for (let x = x0, i = y * W + x0; x <= x1; x++, i++, u += ux, v += vx) {
        const w = 1 - u - v; if (u < -1e-4 || v < -1e-4 || w < -1e-4) continue; const Z = u * Za + v * Zb + w * Zc; if (Z <= z[i]) continue; z[i] = Z;
        const nx = u * X0 + v * X1 + w * X2, ny = u * Y0 + v * Y1 + w * Y2, nz = u * N0 + v * N1 + w * N2, l = 1 / (Math.sqrt(nx * nx + ny * ny + nz * nz) || 1);
        shade(nx * l, ny * l, nz * l, u * Va + v * Vb + w * Vc, o, u, v, w, A, B, C); const k = 4 * i; d[k] = o[0]; d[k + 1] = o[1]; d[k + 2] = o[2]; d[k + 3] = o[3];
      } }
    } };
  return S;
}

/* ---------- Meshes ---------- */
const spheres = {};
export function icosphere(level = 4) { // unit sphere: {pos, tri}
  if (spheres[level]) return spheres[level];
  const f = (1 + Math.sqrt(5)) / 2; let V = [[-1, f, 0], [1, f, 0], [-1, -f, 0], [1, -f, 0], [0, -1, f], [0, 1, f], [0, -1, -f], [0, 1, -f], [f, 0, -1], [f, 0, 1], [-f, 0, -1], [-f, 0, 1]].map(unit);
  let T = [[0, 11, 5], [0, 5, 1], [0, 1, 7], [0, 7, 10], [0, 10, 11], [1, 5, 9], [5, 11, 4], [11, 10, 2], [10, 7, 6], [7, 1, 8], [3, 9, 4], [3, 4, 2], [3, 2, 6], [3, 6, 8], [3, 8, 9], [4, 9, 5], [2, 4, 11], [6, 2, 10], [8, 6, 7], [9, 8, 1]];
  for (let l = 0; l < level; l++) { const m = new Map(), mid = (a, b) => { const k = a < b ? a * 1e6 + b : b * 1e6 + a; if (!m.has(k)) { m.set(k, V.length); V.push(unit([V[a][0] + V[b][0], V[a][1] + V[b][1], V[a][2] + V[b][2]])); } return m.get(k); };
    T = T.flatMap(([a, b, c]) => { const x = mid(a, b), y = mid(b, c), z = mid(c, a); return [[a, x, z], [x, b, y], [z, y, c], [x, y, z]]; }); }
  return (spheres[level] = { dirs: V, tri: Uint32Array.from(T.flat()) });
}
export function normals(pos, tri, N = new Float32Array(pos.length)) {
  N.fill(0);
  for (let t = 0; t < tri.length; t += 3) { const a = 3 * tri[t], b = 3 * tri[t + 1], c = 3 * tri[t + 2], ux = pos[b] - pos[a], uy = pos[b + 1] - pos[a + 1], uz = pos[b + 2] - pos[a + 2], vx = pos[c] - pos[a], vy = pos[c + 1] - pos[a + 1], vz = pos[c + 2] - pos[a + 2];
    const x = uy * vz - uz * vy, y = uz * vx - ux * vz, z = ux * vy - uy * vx; for (const k of [a, b, c]) { N[k] += x; N[k + 1] += y; N[k + 2] += z; } }
  return N;
}
// The same camera as the kit's view3, on flat arrays; sc is the pixel ratio of the sheet.
export function camera(pos, N, { cx, cy, scale, yaw, pitch, persp = 6 }, P, M) {
  const a = Math.cos(yaw), b = Math.sin(yaw), c = Math.cos(pitch), d = Math.sin(pitch);
  for (let i = 0; i < pos.length; i += 3) {
    const X = a * pos[i] + b * pos[i + 2], Z0 = -b * pos[i] + a * pos[i + 2], Y = c * pos[i + 1] - d * Z0, Z = d * pos[i + 1] + c * Z0, k = persp / (persp - Z);
    P[i] = cx + X * scale * k; P[i + 1] = cy - Y * scale * k; P[i + 2] = Z;
    if (N) { const x = a * N[i] + b * N[i + 2], z0 = -b * N[i] + a * N[i + 2]; M[i] = x; M[i + 1] = c * N[i + 1] - d * z0; M[i + 2] = d * N[i + 1] + c * z0; }
  }
}
// Smoky glass: amber where the value is positive, teal where negative, plain where zero.
const UP = phaseRGB(0), DOWN = phaseRGB(0.75);
export function glass(nx, ny, nz, v, o) {
  const f = Math.max(0, -0.45 * nx + 0.62 * ny + 0.64 * nz), r0 = 1 - Math.min(1, Math.abs(nz)), rim = r0 * r0 * r0, s0 = Math.max(0, -0.28 * nx + 0.45 * ny + 0.85 * nz), sp = s0 > 0.9 ? s0 ** 64 * 120 : 0, t = Math.min(1, Math.abs(v)), q = v > 0 ? UP : DOWN, l = 0.13 + 0.62 * f + 0.55 * rim;
  o[0] = (176 + (q[0] - 176) * t) * l + sp; o[1] = (168 + (q[1] - 168) * t) * l + sp; o[2] = (200 + (q[2] - 200) * t) * l + sp; o[3] = 255;
}
// A shape r(direction) around a centre: call shape() when it changes, draw() every frame.
export function blob(level = 4) {
  const { dirs, tri } = icosphere(level), n = dirs.length, pos = new Float32Array(3 * n), N = new Float32Array(3 * n), P = new Float32Array(3 * n), M = new Float32Array(3 * n), V = new Float32Array(n), S = {};
  const B = { dirs, V, max: 1 };
  B.shape = (r, v) => { B.max = 0; for (let i = 0; i < n; i++) { const d = dirs[i], R = r(d, i); B.max = Math.max(B.max, R); pos[3 * i] = R * d[0]; pos[3 * i + 1] = R * d[1]; pos[3 * i + 2] = R * d[2]; V[i] = v(R, i); } normals(pos, tri, N); };
  B.draw = (g, cam, { lines = [], tint = glass } = {}) => {
    S.s ??= sheet(); S.pace ??= pace(); const k = S.pace.k, R = cam.scale * B.max * 1.25, s = S.s.size(2 * R * k, 2 * R * k);
    S.pace.time(() => { s.wipe(); camera(pos, N, { ...cam, cx: R * k, cy: R * k, scale: cam.scale * k }, P, M); s.mesh(P, M, V, tri, tint, true); s.show(); }); g.ctx.drawImage(s.c, cam.cx - R, cam.cy - R, 2 * R, 2 * R);
    if (!lines.length) return; const c = g.ctx; c.beginPath(); // contour lines on the near side
    for (let t = 0; t < tri.length; t += 3) { const a = tri[t], b = tri[t + 1], e = tri[t + 2]; if (M[3 * a + 2] + M[3 * b + 2] + M[3 * e + 2] < 0) continue; const lo = Math.min(V[a], V[b], V[e]), hi = Math.max(V[a], V[b], V[e]);
      const px = Math.round((P[3 * a] + P[3 * b] + P[3 * e]) / 3), py = Math.round((P[3 * a + 1] + P[3 * b + 1] + P[3 * e + 1]) / 3); if ((P[3 * a + 2] + P[3 * b + 2] + P[3 * e + 2]) / 3 < (s.z[py * s.W + px] ?? 0) - 0.05) continue; // hidden behind a nearer part
      for (const L of lines) { if (L <= lo || L > hi) continue; let first = true; for (const [p, q] of [[a, b], [b, e], [e, a]]) if ((V[p] < L) !== (V[q] < L)) { const u = (L - V[p]) / (V[q] - V[p]), x = cam.cx - R + (P[3 * p] + u * (P[3 * q] - P[3 * p])) / k, y = cam.cy - R + (P[3 * p + 1] + u * (P[3 * q + 1] - P[3 * p + 1])) / k; first ? c.moveTo(x, y) : c.lineTo(x, y); first = false; } } }
    c.strokeStyle = "rgba(243,236,223,.38)"; c.lineWidth = 1; c.stroke(); };
  return B;
}
// Turn a 3-D view by dragging.
export const turn = (s, g, dx, dy) => { s.yaw += dx * 0.008; s.pitch = Math.max(-1.3, Math.min(1.3, s.pitch + dy * 0.008)); };

/* ---------- A hand stepping round a dial by one fixed angle ---------- */
export function closes(theta, max = 400) { for (let n = 1; n <= max; n++) { const r = (n * theta) / TAU; if (Math.abs(r - Math.round(r)) < 1e-9) return n; } return 0; }
export function walk(g, cx, cy, r, theta, steps, { width = 1, alpha = 0.8, start = -Math.PI / 2, rim = true } = {}) {
  if (rim) g.ring(cx, cy, r, g.faint, 1); const at = (n) => [cx + r * Math.cos(start + n * theta), cy + r * Math.sin(start + n * theta)], whole = Math.floor(steps), end = closes(theta, 60);
  const upto = end ? Math.min(whole, end) : whole;
  for (let n = 0; n < upto; n++) g.line([at(n), at(n + 1)], g.phase((n * theta) / TAU, alpha), width);
  if (!end || whole < end) { const a = at(whole), b = at(whole + 1), u = steps - whole; g.line([a, [g.lerp(a[0], b[0], u), g.lerp(a[1], b[1], u)]], g.phase((whole * theta) / TAU, alpha), width); return [g.lerp(a[0], b[0], u), g.lerp(a[1], b[1], u), 0]; }
  const u = steps % end, w = Math.floor(u), a = at(w), b = at(w + 1); return [g.lerp(a[0], b[0], u - w), g.lerp(a[1], b[1], u - w), end];
}
