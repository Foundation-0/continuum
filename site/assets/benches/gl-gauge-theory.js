// Stretch a map by A = diag(a, 1) and squeeze the readout list by diag(1/a, 1).
// Every answer x·y is unchanged, while squared distances from home become a² and 4.
import { seeded, still } from "./_g5.js";
export const nearest = (P) => P.map((p, i) => { let b = -1, d = Infinity; P.forEach((q, j) => { const D = (p[0] - q[0]) ** 2 + (p[1] - q[1]) ** 2; if (j !== i && D < d) { d = D; b = j; } }); return b; });
export const answers = (P, R) => R.map((r) => P.map((p) => p[0] * r[0] + p[1] * r[1]));
export const stretch = (P, a) => P.map(([x, y]) => [a * x, y]);
export const repairError = (th, sc, a = 4) => 2 * ((sc * Math.cos(th) - a) ** 2 + (sc * Math.cos(th) - 1) ** 2 + 2 * (sc * Math.sin(th)) ** 2);

const R0 = seeded(23), PTS = [[0, 0], [1, 0], [0, 2]], free = (p) => PTS.every((q) => Math.hypot(p[0] - q[0], p[1] - q[1]) > 0.3) && 4 * p[0] ** 2 + p[1] ** 2 > 4.4;
while (PTS.length < 24) { const p = [2.1 * R0() - 1.05, 4.4 * R0() - 2.2]; if (free(p)) PTS.push(p); }
const READ = Array.from({ length: 7 }, (_, i) => [1.15 * Math.cos(0.3 + (i * 2 * Math.PI) / 7), 1.15 * Math.sin(0.3 + (i * 2 * Math.PI) / 7)]), NN = nearest(PTS), ANS = answers(PTS, READ);
export { PTS, READ };
export default {
  live: true, touch: "none",
  controls: [
    { id: "a", label: "Stretch east to west", min: 1, max: 4, step: 0.05, value: 1, fmt: (v) => `${v.toFixed(2)}×`, act: (s) => { s.intro = false; } },
    { type: "button", label: "Undo with the exact squeeze", act: (s) => { s.intro = false; s.set("a", 1); } },
    { id: "fix", type: "toggle", label: "Try turning and resizing instead", value: false },
  ],
  init(s) { s.intro = true; },
  down(s) { s.intro = false; },
  drag(s, g, dx) { const L = Math.max(30, Math.abs(s.pointer.x - s.cx)); s.set("a", g.clamp(s.a * (1 + (Math.sign(s.pointer.x - s.cx) * dx) / L), 1, 4)); },
  draw(g, s) {
    if (s.intro) { const a = still() ? 3 : Math.min(3, 1 + Math.max(0, g.t - 0.5) * 1.1); if (a !== s.a) queueMicrotask(() => s.intro && s.set("a", a)); if (a === 3) s.intro = false; }
    const { w, h } = g, a = s.a, full = Math.min((w / 2 - 14) / 4.25, (h * 0.64 - 20) / 4.7), mh = full * 4.7 + 20, k = s.fix ? Math.min(full, (full * 2) / (1 + a)) : full, cx = (s.cx = w / 2), cy = mh / 2, X = ([x, y]) => [cx + k * x, cy - k * y];
    const Q = stretch(PTS, a), nn = nearest(Q), R = READ.map(([x, y]) => [x / a, y]);
    for (let i = -6; i <= 6; i++) { const x = (i / 5) * 1.05 * a, y = (i / 5) * 2; if (Math.abs(i) <= 6) g.line([X([x, -2.4]), X([x, 2.4])], "rgba(200,190,215,.14)", 1); g.line([X([-1.26 * a, y]), X([1.26 * a, y])], "rgba(200,190,215,.14)", 1); }
    if (s.fix) { const c = (a + 1) / 2; PTS.forEach((p, i) => { const q = X([c * p[0], c * p[1]]); g.dash(q, X(Q[i]), g.phase(0.03, 0.8), 1.2); g.ring(...q, 5, g.phase(0.03, 0.9), 1.4); }); }
    Q.forEach((p, i) => { const ch = nn[i] !== NN[i], b = X(Q[nn[i]]), A = X(p); g.line([A, b], ch ? g.phase(0.25, 0.95) : "rgba(243,236,223,.5)", ch ? 2.6 : 1.4); });
    s.flips = nn.filter((v, i) => v !== NN[i]).length;
    R.forEach((r) => g.arrow(...X([0, 0]), ...X(r), g.phase(0.6, 0.9), 1.4, 7));
    Q.forEach((p, i) => { const [x, y] = X(p); if (i > 2) { g.glow(x, y, 15, 0.12, 0.75); g.dot(x, y, 2.4); } else { g.glow(x, y, 34, i ? 0.12 : 0.75, 1); g.dot(x, y, 5); } });
    const tag = (i, t, dx, dy, al) => { const [x, y] = X(Q[i]); g.text(t, x + dx, y + dy, { size: 15, color: g.ink, align: al, weight: 600 }); }; tag(0, "Home", -10, 22, "right"); tag(1, "A", 11, -8, "left"); tag(2, "B", 12, 5, "left");
    // Answers: one dot per (question, point). Filled for positive, open for negative, size for strength.
    const now = answers(Q, R); s.drift = Math.max(...now.flatMap((r, i) => r.map((v, j) => Math.abs(v - ANS[i][j]))));
    const bx = 16, by = mh + 32, dx = (w - 32) / PTS.length, dy = (h - by - 10) / READ.length, m = Math.min(dx, dy) * 0.5;
    g.text("Every answer the two lists give together", bx, by - 12, { size: 14, color: g.ink });
    now.forEach((r, i) => r.forEach((v, j) => { const x = bx + dx * (j + 0.5), y = by + dy * (i + 0.5), q = Math.max(0.8, m * Math.sqrt(Math.min(1, Math.abs(v) / 2.6))); v > 0 ? g.dot(x, y, q, "rgba(243,236,223,.92)") : g.ring(x, y, q, "rgba(243,236,223,.55)", 1.2); }));
  },
  read: (s) => [["Answers that changed", s.drift < 1e-9 ? "0" : "some", "still"], ["Neighbours that changed", `${s.flips} of ${PTS.length}`, s.flips ? "wrong" : "still"], ["Squared distance, home to A and to B", `${(s.a ** 2).toFixed(1)} and 4.0`], ...(s.fix ? [["Misfit left by the best turn and resize", ((s.a - 1) ** 2).toFixed(2)]] : [])],
  say: (s) => s.fix ? (s.a < 1.03 ? "The maps already match. Stretch one, then see how close turning and resizing can bring it back." : "The open rings are the original map, turned and resized as well as possible. The dashed gaps never close: an uneven stretch needs the exact opposite squeeze.") : s.a < 2 ? "A is the nearest place to home. Stretch the map and squeeze the blue pointers by the same amount, and watch the answers." : s.a < 2.001 ? "Right here A and B are exactly as far from home as each other." : "B is now nearer to home than A, and red lines mark every point with a new nearest neighbour. Not one answer has moved.",
};
