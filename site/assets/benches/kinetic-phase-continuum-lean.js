// The fourth-order test: M(φ) = Σ wᵢ (cᵢ·n)⁴ for n = (cos φ, sin φ). The diagonal weight d is free; the axis
// weight a = 1/6 − 2d keeps every second moment at 1/3. M is a perfect circle only at d = 1/36 (nine arrows).
import { still } from "./_g5.js";
export const weights = (d) => ({ rest: 1 / 3 + 4 * d, axis: 1 / 6 - 2 * d, diag: d });
export const ARROWS = [[1, 0], [0, 1], [-1, 0], [0, -1], [1, 1], [-1, 1], [-1, -1], [1, -1]];
export const moment = (d, fn) => { const w = weights(d); return ARROWS.reduce((t, c, i) => t + (i < 4 ? w.axis : w.diag) * fn(...c), 0); };
export const M = (d, phi) => { const x = Math.cos(phi), y = Math.sin(phi); return moment(d, (a, b) => (a * x + b * y) ** 4); };

const NINE = 1, FIVE = 0, N = 210;
export default {
  live: true, touch: "none",
  controls: [
    { type: "button", label: "Five arrows", act: (s) => s.set("k", FIVE) }, { type: "button", label: "Nine arrows", act: (s) => s.set("k", NINE) },
    { id: "k", label: "Weight on each diagonal", min: 0, max: 2, step: 0.02, value: FIVE, fmt: (v) => (v === 0 ? "none" : `${v.toFixed(2)}/36`) },
    { id: "spin", type: "toggle", label: "Spin the grid", value: true },
  ],
  init(s) { s.psi = 0.3; s.d = s.k / 36; s.p = Array.from({ length: N }, () => ({ u: Math.random(), pick: Math.random(), r: Math.random() - 0.5 })); s.old = []; s.mark = 0; },
  resize(s) { s.old = []; },
  drag(s, g, dx, dy) { const x = s.pointer.x - g.w / 2, y = s.pointer.y - g.h / 2; s.psi -= (x * dy - y * dx) / Math.max(900, x * x + y * y); },
  draw(g, s) {
    const { w, h, ctx } = g, cx = w / 2, cy = h / 2, R = Math.min(w, h) * 0.9, U = R / 3 * 1.02, c = Math.cos(s.psi), n = Math.sin(s.psi), X = (a, b) => [cx + U * (a * c - b * n), cy - U * (a * n + b * c)];
    if (s.spin && !s.pointer.down) s.psi += g.dt * 0.32; s.d += (s.k / 36 - s.d) * (still() ? 1 : Math.min(1, g.dt * 6)); if (Math.abs(s.d - s.k / 36) < 1e-5) s.d = s.k / 36;
    for (let i = -6; i <= 6; i++) { g.line([X(i, -6), X(i, 6)], "rgba(200,190,215,.13)", 1); g.line([X(-6, i), X(6, i)], "rgba(200,190,215,.13)", 1); }
    const q = weights(s.d), rim = (psi, d) => Array.from({ length: 121 }, (_, i) => { const a = (i / 120) * 2 * Math.PI, m = R * M(d, a - psi); return [cx + m * Math.cos(a), cy - m * Math.sin(a)]; });
    if (!s.old.length) for (let i = 26; i--; ) s.old.push(rim(s.psi - i * 0.05, s.d)); s.mark += g.dt; if (s.mark > 0.12) { s.mark = 0; s.old.push(rim(s.psi, s.d)); if (s.old.length > 26) s.old.shift(); }
    const round = Math.abs(s.k - 1) < 0.005, hue = round ? 0.75 : 0.02; ctx.globalCompositeOperation = "lighter"; s.old.forEach((p, i) => g.line(p, g.phase(hue, 0.02 + (0.3 * i) / s.old.length), 1.2)); ctx.globalCompositeOperation = "source-over";
    const now = rim(s.psi, s.d), G = ctx.createRadialGradient(cx, cy, 0, cx, cy, R * 0.45); G.addColorStop(0, g.phase(hue, 0)); G.addColorStop(1, g.phase(hue, 0.35)); g.fill(now, G);
    ctx.save(); ctx.shadowColor = g.phase(hue); ctx.shadowBlur = 18; g.line(now, g.phase(hue), 3, true); ctx.restore(); ctx.setLineDash([2, 7]); g.ring(cx, cy, R / 3, g.ink, 1.6); ctx.setLineDash([]);
    // Arrows: thickness and traffic both follow the weight.
    ARROWS.forEach(([a, b], i) => { const v = i < 4 ? q.axis : q.diag; if (v < 1e-4) return; g.arrow(cx, cy, ...X(a, b), g.ink, 1 + 26 * v, 8 + 60 * v); });
    for (const p of s.p) { p.u += g.dt * 0.7; if (p.u > 1) { p.u = 0; p.pick = Math.random(); } let t = p.pick, i = 0; const v = (j) => (j < 4 ? q.axis : q.diag); while (i < 8 && t > v(i)) t -= v(i++); if (i === 8) { const a = p.r * 60 + g.t; g.glow(cx + 9 * Math.cos(a), cy + 9 * Math.sin(a), 8, hue, 0.35); continue; } const [a, b] = ARROWS[i], e = p.r * 0.1; g.glow(...X(a * p.u - b * e, b * p.u + a * e), 9, hue, 0.85 * Math.sin(Math.PI * p.u)); }
    const px = 16; g.text("Dotted ring: a real gas", px, 26, { size: 14, color: g.ink }); g.text(w < 480 ? "Bright shape: the arrows" : "Bright shape: what the arrows give in each direction", px, 45, { size: 14, color: g.phase(hue) });
  },
  read: (s) => [["Along a grid line", M(s.d, 0).toFixed(3)], ["Between grid lines", M(s.d, Math.PI / 4).toFixed(3), Math.abs(M(s.d, Math.PI / 4) - 1 / 3) < 1e-4 ? "still" : "wrong"], ["A real gas, any direction", "0.333"]],
  say: (s) => s.k === 0 ? "Five arrows: one resting, four along the grid. The gas they imitate is dented on the diagonals, so it gives its grid away as it spins." : Math.abs(s.k - 1) < 0.005 ? "Nine arrows with the right weights, and the shape is a perfect circle. Spin the grid as much as you like: this test cannot tell which way it points." : s.k < 1 ? "A little weight on the diagonals fills in the dents. Keep going until the shape meets the dotted ring." : "Too much weight on the diagonals, and now the shape bulges there instead.",
};
