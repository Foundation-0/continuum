// Eighteen printed layers, each turned by θ from the last. The four-fold pattern of layer k is a unit arrow e^(i4kθ);
// what survives in the stack is the length of their sum, |sin 36θ| / (18 |sin 2θ|).
import { glide } from "./_g2.js";
const N = 18, RAD = Math.PI / 180; export const GOLDEN = 180 / ((1 + Math.sqrt(5)) / 2) ** 2;
export const strength = (deg, n = N) => { const q = deg * RAD, d = Math.sin(2 * q); return Math.abs(d) < 1e-9 ? 1 : Math.abs(Math.sin(2 * n * q) / (n * d)); };
export const chain = (deg, n = N) => { const p = [[0, 0]]; for (let k = 0; k < n; k++) { const [x, y] = p[k]; p.push([x + Math.cos(4 * k * deg * RAD), y + Math.sin(4 * k * deg * RAD)]); } return p; };
const go = (v) => (s) => s.set("deg", v);

export default {
  live: true,
  controls: [{ id: "deg", label: "Turn between layers", min: 0, max: 90, step: 0.1, value: 67, fmt: (v) => `${v.toFixed(1)}°` }, { type: "button", label: "90°", act: go(90) }, { type: "button", label: "67°", act: go(67) }, { type: "button", label: "Golden, 68.75°", act: go(GOLDEN) }],
  init(s) { s.th = 88; s.yaw = 0.4; s.sc = 1; s.c = [0, 0]; s.curve = Array.from({ length: 721 }, (_, i) => [i / 8, strength(i / 8)]); },
  down(s, g) { s.on = s.f && s.pointer.y > s.f.y - 20; if (s.on) this.drag(s, g, 0); }, drag(s, g, dx) { s.set("deg", s.on ? g.clamp(Math.round(s.f.invX(s.pointer.x) * 10) / 10, 0, 90) : g.clamp(Math.round((s.deg + dx * 0.06) * 100) / 100, 0, 90)); },
  draw(g, s) {
    const { w, h, ctx } = g, wide = w > 560; s.th = glide(s.th, s.deg, g.dt, 4); s.yaw += g.dt * 0.12; const th = s.th, R = Math.min(w * (wide ? 0.21 : 0.24), h * 0.27), V = g.view3(w * (wide ? 0.27 : 0.27), h * 0.36, R, s.yaw, 0.52, 9), lift = (h * 0.4) / R / N, hue = (k) => (4 * k * th) / 360;
    for (let k = 0; k < N; k++) { const y = (k - (N - 1) / 2) * lift, a = k * th * RAD, c = Math.cos(a), d = Math.sin(a), rim = Array.from({ length: 41 }, (_, i) => V([Math.cos((i * Math.PI) / 20), y, Math.sin((i * Math.PI) / 20)])); g.fill(rim, "rgba(10,9,17,.42)"); g.fill(rim, g.phase(hue(k), 0.1)); g.line(rim, g.phase(hue(k), 0.5), 1); for (let j = -4; j <= 4; j++) { const o = j * 0.22, m = Math.sqrt(1 - o * o); g.line([V([c * m - d * o, y, d * m + c * o]), V([-c * m - d * o, y, -d * m + c * o])], g.phase(hue(k), k === N - 1 ? 1 : 0.55), k === N - 1 ? 2.2 : 1.2); } }
    // the same eighteen directions as arrows, head to tail
    const P = chain(th), xs = P.map((p) => p[0]), ys = P.map((p) => p[1]), span = Math.max(3.2, Math.max(...xs) - Math.min(...xs), Math.max(...ys) - Math.min(...ys)), box = wide ? [w * 0.76, h * 0.34, Math.min(w * 0.38, h * 0.5)] : [w * 0.76, h * 0.34, w * 0.4], mid = [(Math.max(...xs) + Math.min(...xs)) / 2, (Math.max(...ys) + Math.min(...ys)) / 2]; s.sc = glide(s.sc, box[2] / span, g.dt, 6); s.c = s.c.map((x, i) => glide(x, mid[i], g.dt, 8));
    const at = ([x, y]) => [box[0] + (x - s.c[0]) * s.sc, box[1] - (y - s.c[1]) * s.sc]; for (let k = 0; k < N; k++) g.arrow(...at(P[k]), ...at(P[k + 1]), g.phase(hue(k)), 2, 9); const A = at(P[0]), B = at(P[N]); g.glow(...B, 26, 0.02, 0.8); g.line([A, B], g.ink, 3.5); g.dot(...A, 4.5, g.ink); g.dot(...B, 4.5, g.ink);
    g.text("18 layers", w * 0.27, 22, { align: "center", color: g.ink }); g.text(wide ? "their directions, added as arrows" : "added as arrows", box[0], 22, { align: "center", color: g.ink });
    const f = (s.f = g.frame(wide ? 46 : 16, h * 0.74, w - (wide ? 66 : 32), h * 0.17, [0, 90], [0, 1])), v = strength(th), c = s.curve.map(([d, q]) => [f.X(d), f.Y(q)]); g.fill([[f.X(0), f.Y(0)], ...c, [f.X(90), f.Y(0)]], g.phase(0.02, 0.16)); g.line(c, g.phase(0.02), 1.8); g.line([[f.x, f.y + f.h], [f.x + f.w, f.y + f.h]], g.dim, 1); g.dash([f.X(th), f.y - 8], [f.X(th), f.y + f.h], g.ink); g.glow(f.X(th), f.Y(v), 24, 0.02, 1); g.dot(f.X(th), f.Y(v), 5, g.ink);
    g.text("pattern left in the stack", w / 2, f.y - 9, { size: 14, align: "center" }); [0, 45, 90].forEach((d) => g.text(`${d}°`, f.X(d), f.y + f.h + 17, { size: 13, align: d ? (d > 45 ? "right" : "center") : "left" })); if (wide) g.text("100%", f.x - 6, f.y + 5, { size: 13, align: "right" });
  },
  read: (s) => { const v = strength(s.deg); return [["Four-fold pattern left", `${(100 * v).toFixed(2)}%`, v > 0.5 ? "moves" : "still"], ["Turn between layers", `${s.deg.toFixed(2)}°`]]; },
  say: (s) => { const v = strength(s.deg); return v > 0.95 ? "Every layer repeats the same four-fold flaw. The arrows line up and the pattern builds to full strength." : v > 0.3 ? `The arrows still lean the same way, so ${(100 * v).toFixed(0)}% of the pattern survives.` : `The arrows curl back on themselves, and only ${(100 * v).toFixed(0)}% of this one pattern survives. Other patterns would need their own check.`; },
};
