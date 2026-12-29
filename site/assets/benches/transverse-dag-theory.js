// Parts with weight wᵢ and log-gain xᵢ. Total W, average κ₁ = Σwx/W, spread = Σw(x−κ₁)²/W.
// The study counts the spread as negative for a chain and positive for side-by-side branches: κ₂.
import { toward } from "./_g5.js";
export function summary(w, x, wiring) { const W = w.reduce((a, b) => a + b, 0), mean = w.reduce((t, v, i) => t + v * x[i], 0) / W, spread = w.reduce((t, v, i) => t + v * (x[i] - mean) ** 2, 0) / W; return { W, mean, spread, k2: (wiring === "chain" ? -1 : 1) * spread }; }

const N = 300, HI = 4, part = (w, x) => (s) => { s.w = [...w]; s.goal = [...x]; if (s.x?.length !== x.length) s.x = x.map(() => 2); };
const five = part([0.5, 0.125, 0.125, 0.125, 0.125], [1, 3, 3, 3, 3]), two = part([0.5, 0.5], [1, 3]), even = part([0.25, 0.25, 0.25, 0.25], [2, 2, 2, 2]);
const box = (g) => { const wide = g.w > 620, x = wide ? 70 : 26, y = 40, h = g.h * 0.68 - y; return { x, y, w: g.w - 2 * x, h }; };
// Part i as a column of a chain (width = weight, height = gain) or a row of a stack (height = weight, length = gain).
const rects = (s, b) => { let c = 0; return s.w.map((w, i) => { const x = s.x[i] / HI, col = [b.x + c * b.w, b.y + b.h * (1 - x), w * b.w, x * b.h], row = [b.x, b.y + c * b.h, x * b.w, w * b.h], m = s.m; c += w; return col.map((v, k) => v + (row[k] - v) * m); }); };
export default {
  live: true, touch: "none",
  controls: [
    { id: "wiring", type: "choice", label: "Wiring", value: "chain", options: [["chain", "One after another"], ["branch", "Side by side"]] },
    { type: "button", label: "Five uneven parts", act: five }, { type: "button", label: "Two uneven halves", act: two }, { type: "button", label: "All equal", act: even },
  ],
  init(s) { five(s); s.x = [...s.goal]; s.m = 0; s.p = Array.from({ length: N }, () => ({ u: Math.random(), r: Math.random(), v: 0.75 + 0.5 * Math.random() })); s.shown = -1; },
  down(s, g) { const { x, y } = s.pointer; s.grip = rects(s, box(g)).findIndex((r) => (s.wiring === "chain" ? x >= r[0] && x < r[0] + r[2] : y >= r[1] && y < r[1] + r[3])); this.drag(s, g); },
  drag(s, g) { // move one part's gain; the others shift together so that the average stays 2
    const i = s.grip, b = box(g); if (i == null || i < 0 || s.w.length < 2) return; const rest = 1 - s.w[i], others = s.goal.filter((_, j) => j !== i), up = 3.9 - Math.max(...others), dn = Math.min(...others) - 0.1;
    let v = g.clamp(s.wiring === "chain" ? ((b.y + b.h - s.pointer.y) / b.h) * HI : ((s.pointer.x - b.x) / b.w) * HI, 0.1, 3.9), d = g.clamp(((v - s.goal[i]) * -s.w[i]) / rest, -dn, up); s.goal = s.goal.map((x, j) => (j === i ? g.clamp(x - (d * rest) / s.w[i], 0.1, 3.9) : x + d)); },
  draw(g, s) {
    s.x = s.x.map((x, i) => toward(x, s.goal[i], g.dt, 9)); s.m = toward(s.m, s.wiring === "chain" ? 0 : 1, g.dt, 4.5);
    const b = box(g), R = rects(s, b), q = (s.q = summary(s.w, s.goal, s.wiring)), m = s.m, hue = m < 0.5 ? 0.55 : 0.02, live = g.clamp(0.3 + q.spread * 0.7);
    // The shared average: a line across the chain, or down the branches.
    const lineA = [g.lerp(b.x, b.x + b.w / 2, m), g.lerp(b.y + b.h / 2, b.y, m)], lineB = [g.lerp(b.x + b.w, b.x + b.w / 2, m), g.lerp(b.y + b.h / 2, b.y + b.h, m)];
    R.forEach(([x, y, w, h], i) => { g.fill([[x + 1.5, y], [x + w - 1.5, y], [x + w - 1.5, y + h - 2], [x + 1.5, y + h - 2]], "rgba(243,236,223,.06)");
      // the gap between a part and the average, which is what the spread adds up
      const e = m < 0.5 ? [[x + 1.5, b.y + b.h / 2], [x + w - 1.5, b.y + b.h / 2], [x + w - 1.5, y], [x + 1.5, y]] : [[b.x + b.w / 2, y + 1], [b.x + b.w / 2, y + h - 2], [x + w, y + h - 2], [x + w, y + 1]]; if (Math.abs(m - 0.5) > 0.35) g.fill(e, g.phase(hue, 0.28));
      g.line([[x + 1.5, y], [x + w - 1.5, y], [x + w - 1.5, y + h - 2], [x + 1.5, y + h - 2]], "rgba(243,236,223,.35)", 1, true); m < 0.5 ? g.line([[x + 3, y], [x + w - 3, y]], g.ink, 4) : g.line([[x + w, y + 3], [x + w, y + h - 5]], g.ink, 4);
      { const tx = m < 0.5 ? x + w / 2 : x + w + (x + w > b.x + b.w - 40 ? -14 : 14), ty = m < 0.5 ? y - 10 : y + h / 2 + 4; g.text(s.x[i].toFixed(1), tx, ty, { size: 14, color: g.ink, align: m < 0.5 ? "center" : x + w > b.x + b.w - 40 ? "right" : "left", mono: true }); } });
    const ease = (v) => v * v * (3 - 2 * v);
    for (const p of s.p) { p.u += g.dt * 0.17 * p.v; if (p.u > 1) { p.u -= 1; p.r = Math.random(); }
      let c = 0, i = 0; while (i < s.w.length - 1 && p.u > c + s.w[i]) c += s.w[i++]; const k = (p.u - c) / s.w[i], edge = Math.min(0.5, 0.018 / s.w[i]); let xx = s.x[i]; if (k > 1 - edge && i < s.w.length - 1) xx = g.lerp(s.x[i], (s.x[i] + s.x[i + 1]) / 2, ease((k - 1 + edge) / edge)); else if (k < edge && i) xx = g.lerp((s.x[i] + s.x[i - 1]) / 2, s.x[i], ease(k / edge));
      const X0 = b.x + p.u * b.w, Y0 = b.y + b.h - (0.04 + 0.92 * p.r) * (xx / HI) * b.h; let c2 = 0, j = 0; while (j < s.w.length - 1 && p.r > c2 + s.w[j]) c2 += s.w[j++]; const X1 = b.x + p.u * (s.x[j] / HI) * b.w, Y1 = b.y + p.r * b.h, fade = Math.min(1, p.u * 14, (1 - p.u) * 14);
      g.glow(g.lerp(X0, X1, m), g.lerp(Y0, Y1, m), 10, hue, 0.8 * fade); }
    g.dash(lineA, lineB, g.ink, 1.5); g.text("average 2", m < 0.5 ? b.x + 6 : b.x + b.w / 2 + 8, m < 0.5 ? b.y + b.h / 2 - 9 : b.y + b.h + 17, { size: 13, color: g.ink });
    // The signed number.
    const my = g.h * 0.86, mx = g.w / 2, mw = g.w / 2 - 30, X = (v) => mx + (g.clamp(v, -2, 2) / 2) * mw, now = (s.shown = toward(s.shown, q.k2, g.dt, 7)); g.line([[X(-2), my], [X(2), my]], g.faint, 1.5); for (let v = -2; v <= 2; v++) { g.line([[X(v), my - 6], [X(v), my + 6]], v ? "rgba(243,236,223,.45)" : g.ink, v ? 1 : 2); g.text(v < 0 ? `−${-v}` : v > 0 ? `+${v}` : "0", X(v), my + 24, { size: 13, align: "center" }); }
    g.line([[X(0), my], [X(now), my]], g.phase(now < 0 ? 0.55 : 0.02), 5); g.glow(X(now), my, 34, now < 0 ? 0.55 : 0.02, 0.5 + live / 2); g.dot(X(now), my, 6); g.text("chains", X(-2), my - 16, { size: 14, color: g.phase(0.55) }); g.text("branches", X(2), my - 16, { size: 14, align: "right", color: g.phase(0.02) });
  },
  read: (s) => [["Total weight", s.q.W.toFixed(0)], ["Average", s.q.mean.toFixed(2)], ["Signed spread", `${s.q.k2 < -1e-9 ? "−" : s.q.k2 > 1e-9 ? "+" : ""}${s.q.spread.toFixed(2)}`, s.q.spread < 1e-9 ? "still" : s.q.k2 < 0 ? "wrong" : "moves"]],
  say: (s) => s.q.spread < 1e-6 ? "Every part has the same gain, so there is no spread. Rewiring this network changes nothing you can measure here." : s.wiring === "chain" ? "The same total, the same average, joined end to end. The study counts the coloured gaps as negative in a chain, so this network sits on the left." : "The very same parts, now side by side. Total and average have not moved, but the signed spread has jumped to the other side of zero.",
};
