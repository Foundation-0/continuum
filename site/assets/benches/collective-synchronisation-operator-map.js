// Five birds, each turning toward the two it watches: θᵢ″ + ηθᵢ′ = Σⱼ Wᵢⱼ sin(θⱼ − θᵢ), J = χ = 1.
// Growth rate: the largest Re z over z² + ηz + μ = 0, for the nonzero eigenvalues μ of the Laplacian D − W.
import { still } from "./_g5.js";
export const SPOT = [[1, 1], [3, 3], [4, 3], [3, 0], [0, 2]], WATCH = [[3, 4], [0, 2], [1, 3], [0, 1], [0, 1]];
export const oneWay = SPOT.map((_, i) => SPOT.map((_, j) => +WATCH[i].includes(j))), mutual = oneWay.map((r, i) => r.map((v, j) => Math.max(v, oneWay[j][i])));
export function eigen(W) { // characteristic polynomial (Faddeev–LeVerrier), then its roots (Durand–Kerner)
  const n = W.length, L = W.map((r, i) => r.map((v, j) => (i === j ? r.reduce((a, b) => a + b) : 0) - v)), mul = (A, B) => A.map((r) => B[0].map((_, j) => r.reduce((t, v, k) => t + v * B[k][j], 0))); let M = L.map((r) => r.map(() => 0)), c = [1];
  for (let k = 1; k <= n; k++) { M = mul(L, M).map((r, i) => r.map((v, j) => v + (i === j ? c[k - 1] : 0))); c.push(-mul(L, M).reduce((t, r, i) => t + r[i], 0) / k); }
  const cm = (a, b) => [a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]], cd = (a, b) => { const d = b[0] ** 2 + b[1] ** 2; return [(a[0] * b[0] + a[1] * b[1]) / d, (a[1] * b[0] - a[0] * b[1]) / d]; }; let z = Array.from({ length: n }, (_, i) => [3 * Math.cos(1.3 * i + 0.4), 3 * Math.sin(1.3 * i + 0.4)]);
  for (let t = 0; t < 300; t++) z = z.map((a, i) => { let p = [1, 0], q = [1, 0]; for (let k = 1; k <= n; k++) { p = cm(p, a); p[0] += c[k]; } z.forEach((b, j) => { if (i !== j) q = cm(q, [a[0] - b[0], a[1] - b[1]]); }); const d = cd(p, q); return [a[0] - d[0], a[1] - d[1]]; }); return z.sort((a, b) => a[0] - b[0] || a[1] - b[1]);
}
export const growth = (mu, eta) => Math.max(...mu.filter(([a, b]) => Math.hypot(a, b) > 1e-6).map(([a, b]) => { const x = eta * eta / 4 - a, y = -b, r = Math.hypot(x, y); return -eta / 2 + Math.sqrt(Math.max(0, (r + x) / 2)); }));
export const critical = (mu) => Math.max(...mu.filter(([a]) => a > 1e-6).map(([a, b]) => Math.abs(b) / Math.sqrt(a)));
export function advance(th, om, W, eta, dt) { const a = th.map((x, i) => W[i].reduce((t, k, j) => t + (k ? Math.sin(th[j] - x) : 0), 0) - eta * om[i]); om.forEach((_, i) => { om[i] += a[i] * dt; th[i] += om[i] * dt; }); }

const TEMPO = 2.4, LAG = 260, MU = { one: eigen(oneWay), two: eigen(mutual) }, W = (s) => (s.mutual ? mutual : oneWay), wobble = (s) => { const m = s.th.reduce((a, b) => a + b) / 5; return Math.max(...s.th.map((x) => Math.abs(x - m))); };
const calm = (s, amount = 0.05) => { s.th = [amount, -amount / 2, 0, amount / 2, 0]; s.om = [0, 0, 0, 0, 0]; s.log = []; s.wild = 0; }, tick = (s, dt) => { for (let i = 0; i < 4; i++) advance(s.th, s.om, W(s), s.eta, dt / 4); s.log.push([...s.th]); if (s.log.length > LAG) s.log.shift(); };
const place = (g) => { const wide = g.w > g.h, k = wide ? Math.min(g.w * 0.115, g.h * 0.23) : Math.min(g.w * 0.19, g.h * 0.13); return { wide, k, at: ([x, y]) => (wide ? [g.w * 0.46 + k * x, g.h * 0.5 - k * (y - 1.6)] : [g.w * 0.5 + k * (y - 1.6), g.h * 0.62 - k * x]), dir: wide ? 0 : -Math.PI / 2 }; };
export default {
  live: true, touch: "none",
  controls: [
    { id: "eta", label: "Friction on turning", min: 0, max: 1, step: 0.01, value: 0, fmt: (v) => v.toFixed(2) },
    { id: "mutual", type: "toggle", label: "Make attention mutual", value: false }, { type: "button", label: "Fly straight again", act: (s) => calm(s) },
  ],
  init(s) { calm(s); for (let i = 0; i < (still() ? 1000 : 900); i++) tick(s, 0.02); },
  down(s, g) { const f = place(g); SPOT.forEach((p, i) => { const [x, y] = f.at(p); if (Math.hypot(x - s.pointer.x, y - s.pointer.y) < f.k * 0.5) s.om[i] += 0.9; }); },
  draw(g, s) {
    const f = place(g), { ctx } = g, B = SPOT.map(f.at); if (!still()) tick(s, g.dt * TEMPO); s.dev = wobble(s); if (s.dev > 3.2) { s.wild += g.dt; if (s.wild > 6) calm(s); }
    // Wakes: where each bird has been, seen by someone flying along with the flock.
    const ribbon = (p, color, width) => { ctx.beginPath(); p.forEach(([a, b], i) => (i ? ctx.lineTo(a, b) : ctx.moveTo(a, b))); ctx.lineCap = "butt"; ctx.lineJoin = "round"; ctx.strokeStyle = color; ctx.lineWidth = width; ctx.stroke(); };
    const V = f.k * 2.2, m = s.log.length, seg = 1 / 60; SPOT.forEach((_, i) => { let [x, y] = B[i], pts = [[x, y]]; for (let j = m - 1; j > 0; j--) { const a = f.dir - s.log[j][i]; x -= Math.cos(a) * V * seg; y -= Math.sin(a) * V * seg; pts.push([x, y]); }
      for (let j = 0; j + 6 < pts.length; j += 6) { const u = 1 - j / LAG, h = 0.55 + s.log[m - 1 - j][i] / (2 * Math.PI); ctx.globalCompositeOperation = "lighter"; ribbon(pts.slice(j, j + 7), g.phase(h, 0.14 * u), 15 * u + 2); ribbon(pts.slice(j, j + 7), g.phase(h, 0.9 * u), 2.6 * u + 0.5); ctx.globalCompositeOperation = "source-over"; } });
    // Who watches whom.
    const w = W(s); w.forEach((r, i) => r.forEach((v, j) => { if (!v) return; const [a, b] = [B[i], B[j]], two = w[j][i], L = Math.hypot(b[0] - a[0], b[1] - a[1]), u = [(b[0] - a[0]) / L, (b[1] - a[1]) / L], p = f.k * 0.34; if (two && i > j) return; const A = [a[0] + u[0] * p, a[1] + u[1] * p], C = [b[0] - u[0] * p, b[1] - u[1] * p]; two ? g.line([A, C], "rgba(243,236,223,.8)", 2.2) : g.arrow(...A, ...C, "rgba(243,236,223,.5)", 1.3, 10); }));
    B.forEach(([x, y], i) => { const a = f.dir - s.th[i], h = 0.55 + s.th[i] / (2 * Math.PI), q = f.k * 0.3, P = (r, t) => [x + r * q * Math.cos(a + t), y + r * q * Math.sin(a + t)]; g.glow(x, y, f.k * 0.75, h, 0.9); g.fill([P(1.35, 0), P(1.3, 2.35), P(0.45, Math.PI), P(1.3, -2.35)], g.ink); });
    g.text("Arrows show who watches whom", 16, 26, { size: g.w < 480 ? 13 : 14 }); s.rate = growth(s.mutual ? MU.two : MU.one, s.eta);
  },
  read: (s) => [["Small wobbles", s.rate > 5e-4 ? "grow" : s.rate > -5e-4 ? "neither grow nor fade" : "fade", s.rate > 5e-4 ? "wrong" : "still"], ["Growth rate", `${s.rate < -5e-4 ? "−" : ""}${Math.abs(s.rate).toFixed(3)}`], ["Widest heading gap from the average", `${Math.min(999, (s.dev * 180) / Math.PI).toFixed(0)}°`]],
  say: (s) => s.dev > 2.2 ? (s.rate > 5e-4 ? "The flock has shaken itself apart: the wobble fed on one-way attention. Make attention mutual, or add friction, and fly straight again." : "The headings are scattered for now. Small wobbles fade or hold steady with this setting, so try flying straight again.") : s.mutual ? (s.eta < 0.005 ? "Every glance is returned, so the pushes cancel in pairs. The wobble no longer grows, though without friction it never quite dies." : "Every glance is returned and friction soaks up the rest. The flock settles.") : s.rate > 5e-4 ? "A watches B while B watches someone else. The pushes do not cancel, and a wobble too small to notice keeps growing." : "There is now enough friction to outrun the one-way attention, so wobbles fade.",
};
