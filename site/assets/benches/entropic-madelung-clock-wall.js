// Inside a black hole with the "clock wall": space there is a tube whose width r changes with time. The equations are
// those of CLOCK_WALL.md, section 3 (mass 1): K is the expansion rate, s the shear, p the clock. Einstein's case caps nothing.
import { rng } from "./_g6.js";
export function interior({ q = 0, cap = 30, mu = 0, einstein = false, T = 40 } = {}) {
  const w = Math.sqrt(2 / (3 * cap)), E = einstein ? (p) => (2 / 3) * p * p : (p) => cap * Math.sin(w * p) ** 2, K = einstein ? (p) => -p : (p) => -0.75 * cap * w * Math.sin(2 * w * p);
  const r0 = (3 + Math.sqrt(9 - 8 * q * q)) / 4, a0 = Math.sqrt(2 / r0 - 1 - (q * q) / (r0 * r0)), e0 = (2 * mu) / (a0 * r0) ** 2;
  let y = [r0, a0, Math.sqrt((2 / r0 ** 2 - (2 * q * q) / r0 ** 4 + Math.max(-e0, 0)) / 6), einstein ? -Math.sqrt(1.5 * Math.max(e0, 0)) : -Math.asin(Math.sqrt(Math.max(e0, 0) / cap)) / w], t = 0, low = r0, broke = false;
  const f = ([r, a, s, p]) => { const k = K(p), i = 1 / (r * r), c = mu * i / (a * a); return [r * (k / 3 - s), a * (k / 3 + 2 * s), -k * s + (i - 2 * q * q * i * i + c) / 3, i + 3 * s * s + E(p)]; };
  const go = (d, c) => y.map((x, i) => x + c * d[i]), rows = [[0, r0, a0]];
  while (t < T) {
    const a = f(y), h = Math.min(0.02, 0.03 / (1 + Math.abs(a[0] / y[0]) + Math.abs(a[1] / y[1]) + (einstein ? Math.abs(a[3]) / (1 + Math.abs(y[3])) : Math.abs(w * a[3])))), b = f(go(a, h / 2)), c = f(go(b, h / 2)), d = f(go(c, h));
    y = y.map((x, i) => x + (h / 6) * (a[i] + 2 * b[i] + 2 * c[i] + d[i])); t += h; if (!(y[0] > 1e-3 && y[1] > (einstein ? 2e-3 : 1e-6) && Math.abs(y[2]) < 1e5)) { broke = true; break; } low = Math.min(low, y[0]); rows.push([t, y[0], y[1]]);
  }
  const [r, a, s, p] = y; return { rows, low, broke, end: t, off: 6 * s * s - 2 / r ** 2 + (2 * q * q) / r ** 4 + (2 * mu) / (a * r) ** 2 - E(p) };
}
export const floor = (q, cap = 30) => Math.sqrt((Math.sqrt(1 + 2 * cap * q * q) - 1) / cap);
const FALL = { none: 0, light: 0.3, negative: -0.05 }, SHOW = 5.2;
const fate = (s) => (!s.f.broke ? "open" : s.einstein && s.q ? "inner" : s.f.low < 0.01 || s.q === 0 ? "point" : "torn");
export default {
  live: true,
  controls: [
    { id: "einstein", label: "Gravity", type: "choice", value: false, options: [[false, "With the clock wall"], [true, "Einstein's gravity"]] },
    { id: "q", label: "Electric charge of the hole", min: 0, max: 0.9, step: 0.01, value: 0.6, fmt: (v) => (v ? v.toFixed(2) : "none") },
    { id: "fall", label: "What streams through", type: "choice", value: "none", options: [["none", "Nothing"], ["light", "Light, both ways"], ["negative", "Negative energy"]] },
    { type: "button", label: "Fall again", act: (s) => { s.clock = 0; } },
  ],
  init(s) { const r = rng(4); s.clock = 0; s.dust = Array.from({ length: 260 }, () => [r() * 6.283, r(), 0.4 + 0.6 * r()]); },
  draw(g, s) {
    const { w, h, ctx } = g, key = `${s.einstein}|${s.q}|${s.fall}`;
    if (s.key !== key) { s.f = interior({ q: s.q, mu: FALL[s.fall], einstein: s.einstein }); if (s.key) s.clock = Math.max(s.clock, 5); s.key = key; s.fate = fate(s); s.span = s.fate === "torn" ? Math.max(SHOW, s.f.end + 0.4) : SHOW; }
    s.clock += g.dt; const { rows } = s.f, x0 = w * 0.09, X = (w * 0.86) / s.span, cy = h * 0.5, Y = (h * 0.36) / 1.55, tilt = 0.24, last = Math.min(s.span, rows.at(-1)[0]);
    const width = (t) => { let lo = 0, hi = rows.length - 1; while (hi - lo > 1) { const m = (lo + hi) >> 1; if (rows[m][0] <= t) lo = m; else hi = m; } const u = (t - rows[lo][0]) / (rows[hi][0] - rows[lo][0] || 1); return g.lerp(rows[lo][1], rows[hi][1], g.clamp(u)); };
    const put = (t, a) => { const R = Math.min(width(t), 2.4) * Y; return [x0 + t * X + Math.cos(a) * R * tilt, cy + Math.sin(a) * R, Math.cos(a)]; }, hue = (r) => 0.02 + 0.55 * g.clamp((r - 0.15) / 1.3);
    const now = g.clamp(s.clock / 6) * last; ctx.save(); ctx.beginPath(); ctx.rect(0, 0, w, h); ctx.clip();
    // The tube, ring by ring, and the long threads that join them.
    const n = 64; for (let i = 0; i <= n; i++) { const t = (i / n) * last, R = Math.min(width(t), 2.4) * Y, lit = t <= now; ctx.beginPath(); ctx.ellipse(x0 + t * X, cy, Math.max(0.5, R * tilt), Math.max(0.5, R), 0, 0, 6.2832); ctx.strokeStyle = g.phase(hue(width(t)), lit ? 0.42 : 0.1); ctx.lineWidth = 1; ctx.stroke(); }
    for (let k = 0; k < 18; k++) { const a = (k / 18) * 6.2832 + 0.17, line = Array.from({ length: 90 }, (_, i) => put((i / 89) * now, a)); g.line(line, g.phase(0.55, line[0][2] > 0 ? 0.42 : 0.16), 1); }
    for (const [a, u, b] of s.dust) { const t = (u + s.clock * 0.09 * b) % 1 * last; if (t > now) continue; const [x, y, z] = put(t, a); g.dot(x, y, 0.8 + 0.7 * (z + 1), g.phase(hue(width(t)), 0.35 + 0.3 * (z + 1))); }
    const R = Math.min(width(now), 2.4) * Y, end = now >= last - 1e-6 && s.fate !== "open" && rows.at(-1)[0] <= s.span; ctx.beginPath(); ctx.ellipse(x0 + now * X, cy, Math.max(1, R * tilt), Math.max(1, R), 0, 0, 6.2832); ctx.strokeStyle = end ? g.phase(0.25) : g.ink; ctx.lineWidth = 2.6; ctx.stroke();
    if (end) { g.glow(x0 + now * X, cy, s.fate === "point" ? 34 : Math.max(40, R), 0.25, 0.75); if (s.fate === "point") g.dot(x0 + now * X, cy, 3.5, g.ink); }
    ctx.restore();
    if (s.q && !s.einstein && s.fall !== "negative") { const F = floor(s.q) * Y; ctx.setLineDash([3, 5]); for (const d of [-1, 1]) g.line([[x0, cy + d * F], [x0 + s.span * X, cy + d * F]], "rgba(243,236,223,.5)", 1); ctx.setLineDash([]); g.text("never narrower than this", x0 + s.span * X, cy + F + 17, { size: 13, align: "right" }); }
    g.text("Width of space inside", 14, 24, { size: 14, color: g.ink }); g.text("time inside the hole →", w - 14, h - 14, { size: 13, align: "right" });
    if (end) g.text({ point: "crushed to a point", inner: "inner horizon", torn: "torn apart" }[s.fate], Math.min(w - 14, x0 + now * X + 14), cy - Math.max(R, 30) - 12, { size: 15, color: g.phase(0.25), align: x0 + now * X > w * 0.7 ? "right" : "left" });
    s.r = width(now);
  },
  read: (s) => [["Width now", s.r.toFixed(2)], ["Narrowest it gets", s.fate === "point" ? "0" : s.f.low.toFixed(3), s.fate === "open" ? "still" : "wrong"], ...(s.q && !s.einstein && s.fall !== "negative" ? [["Proved floor", floor(s.q).toFixed(3), "still"]] : []), ["How it ends", { open: "it does not", point: "crushed", inner: "at an inner horizon", torn: "torn apart" }[s.fate], s.fate === "open" ? "still" : "wrong"]],
  say: (s) => s.einstein ? (s.q ? "Einstein's gravity carries you to the inner horizon, where light falling in later piles up without limit." : "Einstein's gravity, no charge: space narrows to a point and time ends there.")
    : s.fall === "negative" ? "A thin, steady stream of negative energy ruins the cure. Quantum theory predicts energy of about this kind, so this is the big open question."
    : !s.q ? "Without charge or spin nothing holds the walls apart. The clock wall delays the end but does not prevent it."
    : `The charge pushes back and the clock limits how fast space may shrink. It narrows, bounces and opens again${s.fall === "light" ? ", even with light streaming in from both sides" : ""}.`,
};
