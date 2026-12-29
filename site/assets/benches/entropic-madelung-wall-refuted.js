// A slice through the spinning (Kerr) black hole, M = 1. Colour is the phase of the complex tide z = 1/(r - i a cosθ)³,
// brightness its size. The proposed wall is built from Ricci curvature, which is zero here, so it reads 1 everywhere.
import { raster, big } from "./_g6.js";
export const horizons = (a) => { const q = Math.sqrt(Math.max(0, 1 - a * a)), inner = a * a / (1 + q); return { outer: 1 + q, inner, kappa: a > 0 ? q / (2 * inner) : Infinity }; };
// Slice position (x across, z up) to the hole's own coordinates, then to the tide.
export function tide(x, z, a) {
  const d = x * x + z * z - a * a, r = Math.sqrt((d + Math.sqrt(d * d + 4 * a * a * z * z)) / 2), c = r > 1e-9 ? z / r : Math.sqrt(Math.max(0, 1 - x * x / (a * a || 1)));
  return { r, c, size: (r * r + a * a * c * c) ** -1.5, turn: (3 * Math.atan2(a * c, r)) / (2 * Math.PI) };
}
export const alarm = (beta = 1, ricci = [0, 0, 0, 0]) => ricci.reduce((p, x) => p * (1 - beta * x), 1); // det(1 - β Ric g⁻¹)
const RES = 200;

function dial(g, x, y, r, u, title, value, hue) { // u in 0..1 along the arc
  const a = (v) => Math.PI * (1 + v), p = (v, k) => [x + k * r * Math.cos(a(v)), y + k * r * Math.sin(a(v))];
  g.line(Array.from({ length: 41 }, (_, i) => p(i / 40, 1)), g.dim, 1.5); for (let i = 0; i <= 10; i++) g.line([p(i / 10, 0.9), p(i / 10, 1)], g.dim, 1);
  g.glow(...p(u, 0.86), r * 0.5, hue, 0.9); g.line([[x, y], p(u, 0.86)], g.ink, 2.5); g.dot(x, y, 3.5); g.text(title, x, y + 21, { size: 13, align: "center" }); g.text(value, x, y + 41, { size: 16, color: g.ink, align: "center", mono: true });
}
export default {
  controls: [
    { id: "a", label: "Spin (1 is the most a hole can have)", min: 0.1, max: 1, step: 0.01, value: 0.8, fmt: (v) => v.toFixed(2) },
    { type: "button", label: "Go to the singular ring", act: (s) => { s.px = s.a * 0.97; s.pz = 0.02; } },
    { type: "button", label: "Go outside the hole", act: (s) => { s.px = 1.75; s.pz = 1.1; } },
  ],
  init(s) { s.px = 0.52; s.pz = 0.3; s.painted = null; },
  drag(s, g) { const m = s.map; if (!m) return; s.px = g.clamp((s.pointer.x - m.cx) / m.k, -m.X, m.X); s.pz = g.clamp((m.cy - s.pointer.y) / m.k, -m.Z, m.Z); }, down(s, g) { this.drag(s, g); },
  draw(g, s) {
    const { w, h } = g, foot = 96, H = h - foot, k = Math.min(w / 4.12, H / 4.05), cx = w / 2, cy = H / 2 + 4, m = (s.map = { cx, cy, k, X: w / 2 / k, Z: H / 2 / k }), { outer, inner, kappa } = horizons(s.a);
    const cols = Math.round(RES * Math.min(2, w / H)), rows = RES, key = `${s.a}|${cols}|${w}|${h}`;
    raster(g, s, "im", 0, 0, w, H + 8, cols, rows, s.painted === key ? null : (i, j, o) => {
      const t = tide(((i + 0.5) / cols * w - cx) / k, (cy - (j + 0.5) / rows * (H + 8)) / k, s.a), rgb = g.phaseRGB(t.turn), L = Math.log10(t.size), hot = Math.max(0, L - 0.9) / 1.6, edge = g.clamp((rows - j) / 14);
      for (let q = 0; q < 3; q++) o[q] = Math.min(255, rgb[q] + 200 * hot); o[3] = g.clamp((L + 1.35) / 2.7) ** 1.15 * edge * (0.84 + 0.16 * Math.cos(L * 26));
    }); s.painted = key;
    const oval = (r) => Array.from({ length: 121 }, (_, i) => [cx + k * Math.sqrt(r * r + s.a * s.a) * Math.cos(i * Math.PI / 60), cy + k * r * Math.sin(i * Math.PI / 60)]);
    g.line(oval(outer), g.ink, 2, true); g.line(oval(inner), g.ink, 1.3, true);
    for (const q of [-1, 1]) { g.glow(cx + q * s.a * k, cy, 26, 0.02, 1); g.dot(cx + q * s.a * k, cy, 3); }
    g.text("outer horizon", cx, cy - k * outer - 8, { size: 13, color: g.ink, align: "center" }); if (inner > 0.22) g.text("inner horizon", cx, cy - k * inner - 7, { size: 13, color: g.ink, align: "center" });
    const X = cx + s.px * k, Y = cy - s.pz * k, t = (s.t = tide(s.px, s.pz, s.a)); g.ring(X, Y, 11, g.ground, 5); g.ring(X, Y, 11, g.ink, 2.5); g.dot(X, Y, 2);
    s.where = t.r > outer ? "outside" : t.r > inner ? "between" : "deep"; const R = Math.min(42, w * 0.12), y = h - 46;
    dial(g, w * 0.27, y, R, g.clamp((Math.log10(t.size) + 1.3) / 4.3), "Tide here", big(t.size), 0.02); dial(g, w * 0.73, y, R, 0.5, "Alarm (trips at 0)", alarm().toFixed(3), 0.75); s.kappa = kappa;
  },
  read: (s) => [["Tide at your probe", big(s.t.size)], ["Alarm reading", alarm().toFixed(3), "still"], ["Inner horizon's pull on light", s.kappa.toFixed(2), s.kappa > 0.005 ? "moves" : "still"]],
  say: (s) => s.t.size > 200 ? "You are almost touching the ring, where the tide has no limit. The proposed alarm still reads exactly 1, as if nothing were here." : s.a > 0.995 ? "At top spin the inner horizon goes quiet by itself. The alarm had nothing to do with it: it reads 1 at every spin." : s.where === "outside" ? "Even out here empty space is stretched by tides. The alarm only listens for matter, so it reads exactly 1." : `Drag the probe anywhere. The tide here is ${big(s.t.size)}, yet the alarm that should stop disaster reads exactly 1: empty space contains nothing it can hear.`,
};
