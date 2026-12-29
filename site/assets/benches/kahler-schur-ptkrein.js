// Two linked boxes, one gaining and one losing at rate γ, trading at rate κ: i dψ/dt = Hψ, H = [[iγ,κ],[κ,-iγ]].
// Solved exactly at every instant. The natural modes ±√(κ²-γ²) meet at zero when γ = κ and then leave sideways.
import { glide } from "./_g2.js";
const mul = ([a, b], [c, d]) => [a * c - b * d, a * d + b * c], sum = (...z) => z.reduce(([a, b], [c, d]) => [a + c, b + d]), abs2 = ([a, b]) => a * a + b * b;
export const modes = (g, k) => { const d = k * k - g * g; return d >= 0 ? [Math.sqrt(d), 0] : [0, Math.sqrt(-d)]; };
export const applyH = (g, k, [p, q]) => [sum(mul([0, g], p), mul([k, 0], q)), sum(mul([k, 0], p), mul([0, -g], q))];
export function evolve(g, k, psi, t) { const d = k * k - g * g, w = Math.sqrt(Math.abs(d)), C = w < 1e-7 ? 1 : d > 0 ? Math.cos(w * t) : Math.cosh(w * t), S = w < 1e-7 ? t : (d > 0 ? Math.sin(w * t) : Math.sinh(w * t)) / w, H = applyH(g, k, psi); return psi.map((z, i) => sum(mul([C, 0], z), mul([0, -S], H[i]))); }
// The custom ruler G = [[κ,-iγ],[iγ,κ]]: conserved by the motion.
export const ruler = (g, k, [p, q]) => k * (abs2(p) + abs2(q)) + 2 * mul([p[0], -p[1]], mul([0, -g], q))[0];
const START = [[1, 0], [0, 0]], again = (s) => { s.t = 0; s.log = []; }, both = (g, k) => (s) => { s.set("gamma", g); s.set("kappa", k); again(s); }, HZ = 0.32;

export default {
  live: true,
  controls: [
    { id: "gamma", label: "Gain and loss", min: 0, max: 6, step: 0.05, value: 3, fmt: (v) => v.toFixed(2), act: again }, { id: "kappa", label: "Trading between the boxes", min: 0.5, max: 6, step: 0.05, value: 5, fmt: (v) => v.toFixed(2), act: again },
    { type: "button", label: "Trading wins", act: both(3, 5) }, { type: "button", label: "Exactly balanced", act: both(4, 4) }, { type: "button", label: "Gain wins", act: both(5, 3) },
  ],
  init(s) { again(s); s.top = 4; s.e = [4, 0]; s.gone = 0; s.fade = 0; },
  drag(s, g, dx) { s.set("gamma", g.clamp(Math.round((s.gamma + (dx / g.w) * 7) * 100) / 100, 0, 6)); again(s); },
  draw(g, s) {
    const { w, h } = g, wide = w > 560, G = s.gamma, K = s.kappa; const wild = modes(G, K)[1]; s.t += (g.dt * HZ * 1.6) / (1.6 + 0.45 * wild); const psi = evolve(G, K, START, s.t), I = psi.map(abs2), all = I[0] + I[1]; s.log.push([s.t, ...I]); if (s.log.length > 420) s.log.shift(); if (all > 60) { again(s); s.fade = 1; } s.fade *= Math.exp(-g.dt * 3);
    const cy = h * 0.27, gap = Math.min(w * 0.27, 210), X = [w / 2 - gap, w / 2 + gap], R = Math.min(h * 0.15, w * 0.13), trade = -2 * K * mul([psi[0][0], -psi[0][1]], psi[1])[1]; s.gone += g.clamp(trade / 12, -1.5, 1.5) * g.dt * 130;
    for (let j = 0; j < 9; j++) { const y = cy + (j - 4) * R * 0.09; g.line([[X[0], y], [X[1], y]], `rgba(200,190,215,${0.05 + 0.02 * K})`, 1); }
    const L = X[1] - X[0], flow = Math.min(1, Math.abs(trade) / 10), n = 9; for (let j = 0; j < n; j++) { const d = ((((s.gone + (j * L) / n) % L) + L) % L); for (const o of [-0.25, 0, 0.25]) g.glow(X[0] + d, cy + o * R * Math.sin((d / L) * Math.PI) * 1.4, 7 + 7 * flow, trade > 0 ? 0.02 : 0.75, flow * 0.9); }
    psi.forEach((z, i) => { const b = I[i], hue = Math.atan2(z[1], z[0]) / (2 * Math.PI), r = R * (0.55 + 0.6 * Math.min(1.7, Math.sqrt(b))); g.glow(X[i], cy, r * 1.5, hue, Math.min(0.95, 0.12 + b * 0.6)); if (b > 2) g.glow(X[i], cy, r, hue, Math.min(1, b / 14)); g.ring(X[i], cy, R * 0.8, g.phase(hue, 0.9), 2); const a = Math.atan2(z[1], z[0]), q = Math.min(1, Math.sqrt(b) / 2); g.line([[X[i], cy], [X[i] + R * 0.8 * q * Math.cos(a), cy - R * 0.8 * q * Math.sin(a)]], g.ink, 2); g.text(["gaining", "losing"][i], X[i], Math.min(cy + R * 1.4 + 14, h * 0.5), { size: 15, align: "center", color: g.ink }); });
    g.text("trading", w / 2, cy - R * 0.4 - 12, { size: 13, align: "center" }); if (s.fade > 0.05) g.text("started again", w / 2, cy + R * 0.7 + 14, { align: "center", color: `rgba(243,236,223,${s.fade})` });
    // the two natural modes as sparks on a plane
    const e = modes(G, K); s.e = s.e.map((v, i) => glide(v, e[i], g.dt, 9)); const top = h * 0.56, bh = h - top - 30, side = Math.min(bh, w * (wide ? 0.3 : 0.42)), ox = wide ? w * 0.2 : w * 0.24, oy = top + bh / 2 + 6, u = side / 12.8; g.line([[ox - side / 2, oy], [ox + side / 2, oy]], g.dim, 1); g.line([[ox, oy - side / 2], [ox, oy + side / 2]], g.dim, 1);
    const merged = Math.abs(G - K) < 1e-9; for (const q of [1, -1]) { const x = ox + q * s.e[0] * u, y = oy - q * s.e[1] * u; g.line([[ox, oy], [x, y]], g.phase(s.e[1] > 0.02 ? 0.25 : 0.75, 0.9), 2); g.glow(x, y, merged ? 44 : 22, merged ? 0.02 : s.e[1] > 0.02 ? 0.25 : 0.75, 1); g.dot(x, y, 4.5, g.ink); }
    g.text("steady", ox + side / 2, oy - 7, { size: 13, align: "right" }); g.text("growing", ox + 7, oy - side / 2 + 8, { size: 13 }); g.text("the two natural modes", ox, h - 9, { size: 13, align: "center", color: g.ink });
    // brightness over time, and the ruler that never moves
    const now = Math.max(0.5, s.t), span = Math.min(2.6, now), f = wide ? g.frame(w * 0.42, top + 14, w * 0.54, bh - 8, [now - span, now], [0, 1]) : g.frame(w * 0.5, top + 14, w * 0.46, bh - 8, [now - span, now], [0, 1]), most = Math.max(4, ...s.log.map((q) => q[1] + q[2])); s.top = glide(s.top, most, g.dt, 5); g.line([[f.x, f.y + f.h], [f.x + f.w, f.y + f.h]], g.faint, 1);
    const curve = (k) => s.log.filter((q) => q[0] >= now - span).map((q) => [f.X(q[0]), f.Y(Math.min(1, k(q) / (s.top * 1.08)))]); g.line(curve((q) => q[1]), g.phase(0.02), 2.2); g.line(curve((q) => q[2]), g.phase(0.5), 2.2); const v = ruler(G, K, psi) / K; g.line(curve(() => v), g.ink, 1.6);
    g.text(wide ? "brightness: gaining amber, losing violet, special ruler white" : "ruler in white", f.x + f.w, h - 9, { size: 13, align: "right" }); s.v = v; s.all = all;
  },
  read: (s) => { const e = modes(s.gamma, s.kappa), d = 2 * (s.kappa - s.gamma); return [["Natural modes", e[1] ? `±${e[1].toFixed(2)} i` : e[0] ? `±${e[0].toFixed(2)}` : "one mode, 0", e[1] ? "moves" : "still"], ["Total brightness", s.all?.toFixed(2) ?? ""], ["Ruler reading", s.v?.toFixed(2) ?? ""], ["Ruler on the merging state", (Math.abs(d) < 1e-9 ? 0 : d).toFixed(2)]]; },
  say: (s) => { const d = s.kappa - s.gamma; return Math.abs(d) < 1e-9 ? "Exactly balanced. The two natural modes have become one, and the special ruler measures that state as zero. The glow keeps climbing." : d > 0 ? "Trading wins. The light sloshes back and forth and never runs away. Its brightness swings, but a specially built ruler reads the same all the time." : "Gain wins. One mode explodes and the light runs away. The special ruler still holds steady, but it now gives some states a negative length."; },
};
