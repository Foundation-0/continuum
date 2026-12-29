// A bridge circuit solved from Kirchhoff's laws. Adding a loop flow x raises the heat by exactly x² times the
// loop's own resistance. Effective resistances are also squared distances, so the circuit has a shape in space.
import { cholesky, current, beam, glide, green, later, reff } from "./_g2.js";
export const EDGES = [[0, 1], [1, 2], [2, 3], [3, 0], [0, 2]], WIRES = [2, 3, 5, 7, 11], LOOP = [1, 1, 0, 0, -1];
export function bridge(c = WIRES) {
  const K = green(4, EDGES, c), v = K.map((r) => r[0] - r[1]), i = EDGES.map(([a, b], e) => c[e] * (v[a] - v[b]));
  return { K, v: v.map((x) => x - v[1]), i, R: reff(K, 0, 1), loop: LOOP.reduce((a, l, e) => a + (l * l) / c[e], 0) };
}
export const heat = (i, c = WIRES) => i.reduce((a, x, e) => a + (x * x) / c[e], 0);
export const points = (K) => [...cholesky(K.slice(0, 3).map((r) => r.slice(0, 3))), [0, 0, 0]];
const X = 0.7, remake = (s) => { s.c = [...WIRES.slice(0, 4), s.mid]; s.q = bridge(s.c); s.pts = points(s.q.K); };

export default {
  live: true,
  controls: [
    { id: "view", type: "choice", label: "View", value: "wires", options: [["wires", "The circuit"], ["space", "The circuit as a shape"]] },
    { id: "x", label: "Extra flow round the loop", min: -X, max: X, step: 0.01, value: 0.55, fmt: (v) => v.toFixed(2), act: (s) => (s.free = false) },
    { type: "button", label: "Let nature choose", act: (s) => (s.free = true) },
    { id: "mid", label: "Conductance of the middle wire", min: 0.5, max: 20, step: 0.5, value: 11, act: remake },
  ],
  init(s) { remake(s); s.gone = [0, 0, 0, 0, 0]; s.spin = 0; s.yaw = 0.5; s.wait = 1.6; s.free = false; s.opening = true; },
  down(s) { s.free = s.opening = false; },
  drag(s, g, dx) { if (s.view === "space") s.yaw += dx * 0.01; else s.set("x", g.clamp(s.x + (dx / (s.fw || 300)) * 2 * X, -X, X)); },
  up(s) { if (s.view === "wires") s.free = true; },
  draw(g, s) {
    const { w, h } = g, wide = w > 560;
    if (s.opening && (s.wait -= g.dt) < 0) { s.free = true; s.opening = false; }
    if (s.free && s.x) later(s, "x", glide(s.x, 0, g.dt, 2.6)); if (Math.abs(s.x) < 0.002 && s.free) s.x = 0;
    if (s.view === "space") return space(g, s);
    const box = wide ? [0, 0, w * 0.58, h] : [0, 0, w, h * 0.6], cx = box[2] / 2 + 6, cy = box[3] * 0.5 + 12, a = Math.min(box[2] * 0.4, box[3] * 0.5 - 26);
    const P = [[cx - a, cy], [cx, cy - a * 0.92], [cx + a, cy], [cx, cy + a * 0.92]], tot = s.q.i.map((i, e) => i + s.x * LOOP[e]);
    EDGES.forEach(([p, q], e) => {
      const warm = (tot[e] ** 2 / s.c[e]) * 6; g.line([P[p], P[q]], "rgba(200,190,215,.35)", 1 + Math.sqrt(s.c[e]) * 0.9); beam(g, P[p], P[q], 0.02, warm + 0.06, 34);
      s.gone[e] += tot[e] * g.dt * 190; current(g, P[p], P[q], s.gone[e], 0.02, 0.35 + Math.abs(tot[e]) * 1.5, 5 + 9 * Math.sqrt(Math.abs(tot[e])), 21);
    });
    const [lx, ly, lr] = [cx, cy - a * 0.36, a * 0.2], turn = Math.min(1, Math.abs(s.x) * 3); s.spin += s.x * g.dt * 7;
    if (turn > 0.02) for (let k = 0; k < 3; k++) { const p = s.spin + (k * 2 * Math.PI) / 3, arc = Array.from({ length: 13 }, (_, j) => { const q = p + j * 0.13 * Math.sign(s.x); return [lx + lr * Math.cos(q), ly + lr * Math.sin(q)]; }); g.line(arc.slice(0, -2), g.phase(0.5, turn), 2.5); const [[x0, y0], [x1, y1]] = [arc[9], arc[12]], q = Math.atan2(y1 - y0, x1 - x0); g.fill([[x1, y1], [x1 - 13 * Math.cos(q - 0.45), y1 - 13 * Math.sin(q - 0.45)], [x1 - 13 * Math.cos(q + 0.45), y1 - 13 * Math.sin(q + 0.45)]], g.phase(0.5, turn)); }
    else g.ring(lx, ly, lr, g.faint, 1);
    g.arrow(P[0][0] - Math.min(44, P[0][0] - 6), P[0][1], P[0][0] - 9, P[0][1], g.ink, 2); g.arrow(P[1][0], P[1][1] - 9, P[1][0], P[1][1] - 36, g.ink, 2);
    P.forEach(([x, y]) => { g.dot(x, y, 6, g.ground); g.ring(x, y, 6, g.ink, 1.8); }); g.text("in", P[0][0] - 16, P[0][1] - 14, { align: "right" }); g.text("out", P[1][0] + 12, P[1][1] - 16);
    const f = wide ? g.frame(w * 0.64, h * 0.2, w * 0.32, h * 0.56, [-X, X], [0, 0.75]) : g.frame(26, h * 0.67, w - 52, h * 0.24, [-X, X], [0, 0.75]); s.fw = f.w;
    const E = (x) => s.q.R + x * x * s.q.loop; g.fill([[f.X(-X), f.y + f.h], ...Array.from({ length: 41 }, (_, k) => { const x = -X + (k * X) / 20; return [f.X(x), f.Y(Math.min(0.8, E(x)))]; }), [f.X(X), f.y + f.h]], g.phase(0.02, 0.09));
    g.plot(f, (x) => Math.min(0.8, E(x)), -X, X, g.phase(0.02, 0.9), 2); g.dash([f.x, f.Y(s.q.R)], [f.x + f.w, f.Y(s.q.R)], g.dim); g.line([[f.x, f.y + f.h], [f.x + f.w, f.y + f.h]], g.faint, 1);
    const by = f.Y(E(s.x)); if (Math.abs(s.x) > 0.01) g.line([[f.X(s.x), f.Y(s.q.R)], [f.X(s.x), by]], g.phase(0.5), 3); g.glow(f.X(s.x), by, 26, 0.02, 1); g.dot(f.X(s.x), by, 6, g.ink);
    g.text("total heat", f.x + f.w / 2, f.y + (wide ? -8 : 10), { align: "center" }); g.text("least possible", f.x + f.w / 2, f.Y(s.q.R) + 18, { size: 13, align: "center" }); g.text("extra loop flow", f.x + f.w / 2, f.y + f.h + 18, { size: 13, align: "center" });
  },
  read: (s) => { const H = heat(s.q.i.map((i, e) => i + s.x * LOOP[e]), s.c); return s.view === "space" ? [["Resistance, in to out", s.q.R.toFixed(4)], ["Distance squared, in to out", s.pts[0].reduce((a, x, k) => a + (x - s.pts[1][k]) ** 2, 0).toFixed(4)]] : [["Total heat", H.toFixed(4)], ["Least possible heat", s.q.R.toFixed(4)], ["Heat of the loop flow alone", (s.x * s.x * s.q.loop).toFixed(4)]]; },
  say: (s) => s.view === "space" ? "Same circuit, drawn as four points in space. The squared distance between two points is the resistance between them. Change the middle wire and the shape bends." : Math.abs(s.x) < 0.01 ? "Left alone, the current splits the one way that makes the least heat. Drag sideways to force extra flow round the upper loop." : `Extra flow is being forced round the upper loop. The heat rises by ${(s.x * s.x * s.q.loop).toFixed(3)}, exactly what the loop flow would make by itself.`,
};
function space(g, s) {
  s.yaw += g.dt * 0.25; const c = [0, 1, 2].map((k) => s.pts.reduce((a, p) => a + p[k], 0) / 4), size = Math.max(...s.pts.map((p) => Math.hypot(...p.map((x, k) => x - c[k]))));
  const V = g.view3(g.w / 2, g.h * 0.48, (Math.min(g.w, g.h) * 0.44) / Math.max(size, 0.25), s.yaw, 0.42), P = s.pts.map((p) => V([p[0] - c[0], p[2] - c[2], p[1] - c[1]]));
  for (const f of [[0, 1, 2], [0, 1, 3], [0, 2, 3], [1, 2, 3]]) g.fill(f.map((i) => P[i]), "rgba(255,190,120,.05)");
  for (let i = 0; i < 4; i++) for (let j = i + 1; j < 4; j++) { const wire = EDGES.some(([a, b]) => Math.min(a, b) === i && Math.max(a, b) === j), first = i + j === 1; if (wire) beam(g, P[i], P[j], 0.02, first ? 1 : 0.4, 22); (wire ? g.line([P[i], P[j]], first ? g.ink : g.phase(0.02, 0.7), first ? 2.5 : 1.3) : g.dash(P[i], P[j], g.dim)); }
  g.text("bright line: in to out. Dashed: no wire there.", g.w / 2, g.h - 16, { align: "center" });
  P.forEach(([x, y], i) => { g.glow(x, y, 30, 0.02, 0.9); g.dot(x, y, 5, g.ink); if (i < 2) g.text(["in", "out"][i], x, y - 14, { color: g.ink, size: 16, align: "center" }); });
}
