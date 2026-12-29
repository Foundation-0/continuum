// Averaging grain. Each point of a surface carries noise; the mean of n independent looks has
// roughness 1/√n. If a share ρ of the grain is the same in every look, the floor is √ρ and averaging stops helping.
import { rng, normal, wrap } from "./_g6.js";
export const expected = (n, rho) => Math.sqrt(rho + (1 - rho) / n);
const COLS = 96, ROWS = 38, LAYERS = 128, P = COLS * ROWS;
export function layers(seed = 7, points = P, count = LAYERS) {
  const r = rng(seed), pre = new Float32Array((2 * count + 1) * points), same = Float32Array.from({ length: points }, () => normal(r)), one = Float32Array.from({ length: count * points }, () => normal(r));
  for (let k = 0; k < 2 * count; k++) for (let p = 0; p < points; p++) pre[(k + 1) * points + p] = pre[k * points + p] + one[(k % count) * points + p];
  return { pre, same, points, mean: (p, n, from, rho) => Math.sqrt(rho) * same[p] + Math.sqrt(1 - rho) * (pre[(from + n) * points + p] - pre[from * points + p]) / n };
}
const looks = (u, top) => Math.max(1, Math.round(2 ** (u * top)));

export default {
  live: true,
  controls: [
    { type: "button", label: "All grain independent", act: (s) => s.set("rho", 0) },
    { type: "button", label: "Some grain always the same", act: (s) => s.set("rho", 0.24) },
    { id: "top", label: "Looks averaged at the right edge", min: 0, max: 7, step: 1, value: 7, fmt: (v) => String(2 ** v) },
    { id: "rho", label: "Share of the grain that repeats", min: 0, max: 0.6, step: 0.02, value: 0, fmt: (v) => `${Math.round(100 * v)}%` },
  ],
  init(s) { s.L = layers(); s.at = 0.86; },
  drag(s, g) { s.at = g.clamp((s.pointer.x - g.w * 0.05) / (g.w * 0.9)); }, down(s, g) { this.drag(s, g); },
  draw(g, s) {
    const { w, h } = g, from = Math.floor(g.t * 11) % LAYERS, x0 = w * 0.05, W = w * 0.9, top = h * 0.2, base = h * 0.71, amp = h * 0.026, rough = new Float64Array(COLS);
        for (let j = 0; j < ROWS; j++) { // back to front, each line hiding what is behind it
      const v = j / (ROWS - 1), y = g.lerp(top, base, v ** 1.15), pts = [];
      for (let i = 0; i < COLS; i++) {
        const u = i / (COLS - 1), n = looks(u, s.top), e = s.L.mean(j * COLS + i, n, from, s.rho), ring = Math.hypot((u - 0.62) / 0.26, (v - 0.56) / 0.34); rough[i] += e * e;
        pts.push([x0 + u * W, y - amp * e - h * 0.2 * Math.exp(-(((ring - 0.55) / 0.3) ** 2))]);
      }
      if (j === 21) g.glow(x0 + 0.62 * W, y - h * 0.03, w * 0.17, 0.04, 0.75);
      g.fill([...pts, [x0 + W, y + h * 0.16], [x0, y + h * 0.16]], "rgba(12,10,20,.82)"); g.line(pts, `rgba(243,236,223,${0.2 + 0.7 * v})`, 1 + 0.4 * v);
    }
    const f = g.frame(x0, h * 0.8, W, h * 0.13, [0, 1], [0, 1.15]), bin = (i) => { let t = 0, c = 0; for (let k = Math.max(0, i - 3); k <= Math.min(COLS - 1, i + 3); k++) { t += rough[k] / ROWS; c++; } return Math.sqrt(t / c); };
    g.fill([[0, h * 0.775], [w, h * 0.775], [w, h], [0, h]], "rgba(12,10,20,.86)"); g.line([[x0, f.Y(0)], [x0 + W, f.Y(0)]], g.faint, 1);
    for (let i = 0; i < COLS; i += 2) g.glow(f.X(i / (COLS - 1)), f.Y(bin(i)), 7, 0.04, 0.8);
    g.plot(f, (u) => expected(looks(u, s.top), s.rho), 0, 1, g.ink, 1.4);
    const i = Math.round(s.at * (COLS - 1)), X = f.X(s.at); s.n = looks(i / (COLS - 1), s.top); s.meas = bin(i); g.dash([X, h * 0.075], [X, f.Y(0)], "rgba(243,236,223,.55)");
    g.text(`${s.n} look${s.n > 1 ? "s" : ""}`, g.clamp(X, x0 + 40, x0 + W - 40), h * 0.055, { size: 16, color: g.ink, align: "center" });
    g.text("Roughness left over", x0, h * 0.772, { size: 13 }); wrap(g, "one look", x0, h - 8, W, { size: 13 }); g.text(`${2 ** s.top} averaged`, x0 + W, h - 8, { size: 13, align: "right" });
  },
  read: (s) => [["Roughness measured", s.meas.toFixed(2)], ["Expected at this point", expected(s.n, s.rho).toFixed(2)], ["Lowest it can ever go", Math.sqrt(s.rho).toFixed(2), s.rho ? "stuck" : ""]],
  say: (s) => s.rho > 0 ? `Part of the grain is the same in every look, so averaging gets stuck near ${Math.sqrt(s.rho).toFixed(2)}. Before trusting that grain turns smooth, you must check which kind you have.` : `On the left, single looks. On the right, ${2 ** s.top} averaged, and a hidden shape rises out of the static. The chat hoped a black hole's inside calms like this; the picture alone does not show that it does.`,
};
