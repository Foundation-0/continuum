// Ripples falling into the round "wall" hole, f = 1 - (r²/β)(1 - e^{-y}), y = 2βM/r³, β = 1/2. Their squared speed is
// c² = 1 - 3y: where it is negative they stop oscillating and grow. Amplitudes integrate the exact twist-mode equation.
import { raster, words } from "./_g6.js";
const B = 0.5;
export const y = (r, M = 1) => (2 * B * M) / r ** 3, speed2 = (r, M = 1) => 1 - 3 * y(r, M), metric = (r, M = 1) => 1 + (r * r / B) * Math.expm1(-y(r, M)), border = (M = 1) => Math.cbrt(6 * B * M);
export function horizons(M = 1) { const f = (r) => metric(r, M); let lo = null, hi = null; const n = 4000, X = 3 * M + 1;
  for (let i = 1; i < n; i++) { let a = (i * X) / n, b = ((i + 1) * X) / n; const fa = f(a); if (fa > 0 === f(b) > 0) continue; for (let k = 0; k < 50; k++) { const c = (a + b) / 2; if (f(c) > 0 === fa > 0) a = c; else b = c; } if (lo === null) lo = b; else hi = b; } return hi ? { inner: lo, outer: hi } : null; }
// ln|Q| of the mode with ℓ lobes along the dive, started at rest at `from`. pull: true = the wall, false = Einstein's vacuum hole.
export function dive(ell, from, to, M = 1, pull = true, steps = 1200) {
  const lam = (ell - 1) * (ell + 2), dr = (to - from) / steps, out = [[from, 0, 1]]; let Q = 1, P = 0, ln = 0, r = from;
  const rate = (r, q, p) => { const e = pull ? y(r, M) : 0, f = pull ? metric(r, M) : 1 - (2 * M) / r; return [p * Math.exp(e) * (1 - 3 * e) * r * r / f, lam * Math.exp(-e) * q / r ** 4]; };
  for (let i = 0; i < steps; i++) {
    const a = rate(r, Q, P), b = rate(r + dr / 2, Q + dr / 2 * a[0], P + dr / 2 * a[1]), c = rate(r + dr / 2, Q + dr / 2 * b[0], P + dr / 2 * b[1]), d = rate(r + dr, Q + dr * c[0], P + dr * c[1]);
    Q += dr / 6 * (a[0] + 2 * b[0] + 2 * c[0] + d[0]); P += dr / 6 * (a[1] + 2 * b[1] + 2 * c[1] + d[1]); r += dr; const k = Math.max(1, Math.abs(Q), Math.abs(P)); Q /= k; P /= k; ln += Math.log(k); out.push([r, ln + Math.log(Math.abs(Q) + 1e-300), Math.sign(Q)]);
  } return out;
}
export const growth10 = (d) => Math.max(0, ...d.map((p) => p[1])) / Math.LN10;
const N = 220;
export default {
  live: true,
  controls: [
    { id: "wall", label: "Gravity", type: "choice", value: true, options: [[true, "With the smoothing wall"], [false, "Einstein's gravity"]] },
    { id: "ell", label: "Bumps on the ripple", min: 2, max: 20, step: 1, value: 10 },
    { id: "deep", label: "Depth of the fall", min: 0, max: 1, step: 0.002, value: 0, fmt: (v) => `${Math.round(100 * v)}%`, act: (s) => { s.auto = false; } },
    { type: "button", label: "Fall again", act: (s) => { s.auto = true; s.clock = 0; } },
  ],
  init(s) { s.auto = true; s.clock = 3; s.hz = horizons(1); },
  drag(s, g) { const { x, y } = s.pointer, r = Math.hypot(x - g.w / 2, y - s.cy) / s.k; s.auto = false; s.set("deep", g.clamp((s.r0 - r) / (s.r0 - s.r1))); }, down(s, g) { this.drag(s, g); },
  draw(g, s) {
    const { w, h } = g, { inner } = s.hz, outer = s.wall ? s.hz.outer : 2, cx = w / 2, tight = w < h + 130, k = (s.k = Math.min(w, h - (tight ? 92 : 40)) / 2 / 2.06), cy = (s.cy = tight ? Math.max(62 + 1.9 * k, h / 2) : h / 2 - 8), rb = border(), key = `${s.ell}|${s.wall}`; s.r0 = outer * 0.985; s.r1 = inner * 1.02;
    if (s.key !== key) { s.key = key; s.d = dive(s.ell, s.r0, s.r1, 1, s.wall); s.peak = growth10(s.d); s.painted = -1;
      s.lobe = Float32Array.from({ length: N * N }, (_, i) => Math.cos(s.ell * Math.atan2(((i / N | 0) + 0.5) / N - 0.5, ((i % N) + 0.5) / N - 0.5))); }
    if (s.auto) { s.clock += g.dt; s.set("deep", g.clamp((s.clock % 9) / 6.5)); }
    const amp = (r) => { const u = g.clamp((s.r0 - r) / (s.r0 - s.r1)) * (s.d.length - 1), q = s.d[Math.round(u)]; return q; }, rp = g.lerp(s.r0, s.r1, s.deep), show = (q) => (q[1] > 0 ? 1 + q[1] / 5 : Math.exp(q[1])) * q[2];
    const q = amp(rp), A = 0.05 * show(q);
    raster(g, s, "im", cx - 2.06 * k, cy - 2.06 * k, 4.12 * k, 4.12 * k, N, N, s.painted === s.deep ? null : (i, j, o) => {
      const X = ((i + 0.5) / N - 0.5) * 4.12, Y = ((j + 0.5) / N - 0.5) * 4.12, r = Math.hypot(X, Y), red = s.wall && r < rb, rgb = g.phaseRGB(red ? 0.23 : 0.72); o[0] = rgb[0]; o[1] = rgb[1]; o[2] = rgb[2];
      const seen = (r - rp - A * s.lobe[j * N + i]) * N / 4; let a = red ? 0.13 : 0.1; if (r > outer) a = 0.1 * Math.max(0, 1 - (r - outer) * 9) * 1.5; else if (seen > 0 && r > inner) { const v = show(amp(r)) * s.lobe[j * N + i], t = Math.min(1, Math.abs(v) / (red ? 4 : 1.3)); a += t * 0.72 * Math.min(1, seen); const hot = red ? Math.max(0, Math.abs(v) - 2.5) * 34 : 0; o[0] += hot; o[1] += hot; o[2] += hot; for (let q = 0; q < 3; q++) o[q] = Math.min(255, o[q]); }
      if (r < inner) a = 0.03; o[3] = a;
    }); s.painted = s.deep;
    if (s.wall) { g.ctx.setLineDash([4, 5]); g.ring(cx, cy, rb * k, g.ink, 1.3); g.ctx.setLineDash([]); } g.ring(cx, cy, outer * k, g.ink, 2); if (s.wall) g.ring(cx, cy, inner * k, g.ink, 1.5);
    const skin = Array.from({ length: 361 }, (_, i) => { const t = i * Math.PI / 180, R = Math.max(0.02, rp + A * Math.cos(s.ell * t)); return [cx + k * R * Math.cos(t), cy + k * R * Math.sin(t)]; });
    g.line(skin, "rgba(243,236,223,.25)", 7, true); g.line(skin, g.ink, 2.6, true);
    s.grow = Math.max(0, q[1]) / Math.LN10; s.c2 = s.wall ? speed2(rp) : 1; s.r = rp;
    g.text("The ripple has grown", 14, 26, { size: 13 }); g.text(s.grow < 0.3 ? "not at all" : `${words(10 ** s.grow)} times`, 14, 50, { size: 20, color: g.ink });
    g.text("A round hole, bumpy only by this ripple", cx, h - 12, { size: 13, align: "center" });
  },
  read: (s) => [["Radius now", s.r.toFixed(2)], ["Speed squared of ripples here", s.c2 < -99 ? s.c2.toFixed(0) : s.c2.toFixed(2), s.c2 < 0 ? "moves" : "still"]],
  say: (s) => !s.wall ? "Einstein's gravity always pulls the skin back, so the ripple swings and never grows, however fine it is. (Here a hole without spin or charge, down to the same depth.)" : s.c2 > 0 ? "So far the ripple just swings. Past the dashed circle the pull that restores it changes sign." : `Below the dashed circle every bump pushes itself further out. With ${s.ell} bumps it grows about ${words(10 ** s.peak)} times before the inner horizon. The wall that smooths a round hole ruins its ripples.`,
};
