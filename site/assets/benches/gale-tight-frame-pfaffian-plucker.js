// Four arrows on whole-number grid points give six signed areas p_ij. Three products of opposite areas,
// laid end to end as steps, always walk back to zero. A second view measures how evenly the arrows cover directions.
import { still, label } from "./_g3.js";

export const PAIRS = [[0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3]];
export const areas = (A) => PAIRS.map(([i, j]) => A[i][0] * A[j][1] - A[i][1] * A[j][0]);
export const steps = ([p01, p02, p03, p12, p13, p23]) => [p01 * p23, -p02 * p13, p03 * p12]; // sum = Q
export function balance(A) { let a = 0, b = 0, c = 0; for (const [x, y] of A) { a += x * x; b += x * y; c += y * y; } return { a, b, c, gap: (a - c) ** 2 + 4 * b * b }; } // d·tr F² - (tr F)², d = 2
const HUES = [0, 0.27, 0.72], OF = [0, 1, 2, 2, 1, 0], GRID = 10, START = [[7, 2], [2, 7], [-6, 4], [-3, -6]], num = (x) => String(x).replace("-", "−");
const set = (pts) => (s) => { s.goal = pts.map((p) => [...p]); };

export default {
  live: true,
  controls: [
    { type: "choice", id: "view", label: "View", value: "areas", options: [["areas", "Six areas"], ["even", "Balance"]] },
    { type: "button", label: "Shuffle the arrows", act: (s) => { const r = () => Math.round(Math.random() * 18 - 9); s.goal = s.A.map(() => { let p; do p = [r(), r()]; while (Math.hypot(...p) < 4 || Math.hypot(...p) > 9.4); return p; }); } },
    { type: "button", label: "A balanced set", act: set([[7, 3], [-5, 1], [4, -4], [0, -8]]) },
    { id: "bend", label: "Force the first area off by", min: -40, max: 40, step: 1, value: 0, fmt: (v) => (v > 0 ? "+" : "") + num(v) },
  ],
  init(s) { s.A = START.map((p) => [...p]); s.pos = START.map((p) => [...p]); s.hold = -1; s.view3 = 0; },
  down(s, g) { const f = s.f; if (!f) return; let b = 60; s.hold = -1; s.pos.forEach((p, i) => { const d = Math.hypot(f.cx + p[0] * f.u - s.pointer.x, f.cy - p[1] * f.u - s.pointer.y); if (d < b) { b = d; s.hold = i; } }); if (s.hold >= 0) this.drag(s, g); },
  drag(s) { if (s.hold < 0) return; const f = s.f, c = (x) => Math.max(-9, Math.min(9, Math.round(x))); s.goal = null; s.A[s.hold] = [c((s.pointer.x - f.cx) / f.u), c((f.cy - s.pointer.y) / f.u)]; },
  up(s) { s.hold = -1; },
  draw(g, s) {
    const { w, h, ctx } = g, wide = w > 540, k = still() ? 1 : Math.min(1, g.dt * 9), box = wide ? Math.min(w * 0.56, h - 20) / 2 : Math.min(w - 12, h * 0.6) / 2, cx = wide ? 12 + box : w / 2, cy = wide ? h / 2 : 8 + box;
    if (s.hold < 0) { let far = 10; for (const [i, j] of PAIRS) for (const e of [0, 1]) far = Math.max(far, Math.abs(s.A[i][e] + s.A[j][e])); s.far = (s.far || far) + (far - (s.far || far)) * k; } const u = box / (s.far + 0.7); // zoom so every parallelogram fits s.f = { cx, cy, u };
    if (s.goal) { s.A = s.goal; s.goal = null; } s.pos.forEach((p, i) => { p[0] += (s.A[i][0] - p[0]) * k; p[1] += (s.A[i][1] - p[1]) * k; });
    const X = (x) => cx + x * u, Y = (y) => cy - y * u, P = s.pos, p = areas(s.A); if (s.view === "areas") p[0] += s.bend; const S = steps(p), Q = S[0] + S[1] + S[2], B = balance(s.A); s.p = p; s.S = S; s.Q = Q; s.B = B;
    ctx.fillStyle = "rgba(200,190,215,.17)"; for (let i = -GRID; i <= GRID; i++) for (let j = -GRID; j <= GRID; j++) ctx.fillRect(X(i) - 0.7, Y(j) - 0.7, 1.4, 1.4);
    const x0 = wide ? w * 0.61 : 20, x1 = w - 20, y0 = wide ? h * 0.2 : cy + box + 36;
    if (s.view === "areas") {
      ctx.save(); ctx.globalCompositeOperation = "lighter"; PAIRS.forEach(([i, j], n) => { const a = P[i], b = P[j]; g.fill([[X(0), Y(0)], [X(a[0]), Y(a[1])], [X(a[0] + b[0]), Y(a[1] + b[1])], [X(b[0]), Y(b[1])]], g.phase(HUES[OF[n]], 0.2)); }); ctx.restore();
      PAIRS.forEach(([i, j], n) => { const a = P[i], b = P[j], c = [X(a[0] + b[0]), Y(a[1] + b[1])]; g.line([[X(a[0]), Y(a[1])], c, [X(b[0]), Y(b[1])]], g.phase(HUES[OF[n]], 0.75), 1.2); });
      // three steps on a number line, each starting where the last one stopped
      const ends = [0, S[0], S[0] + S[1], Q], top = Math.max(1, ...ends.map(Math.abs)) * 1.12; s.top = (s.top || top) + (top - (s.top || top)) * k; const mid = wide ? x0 + (x1 - x0) * 0.58 : (x0 + x1) / 2, T = (v) => mid + (v / s.top) * (x1 - mid), row = wide ? h * 0.17 : Math.min(40, (h - y0 - 30) / 3.1), lift = wide ? 15 : 7;
      g.line([[mid, y0 - lift - 14], [mid, y0 + 3 * row - row * 0.45]], g.dim, 1); g.text("0", mid, y0 - lift - 20, { size: 14, align: "center", color: g.ink });
      ["first × last", "minus middle pair", "plus the third"].forEach((t, i) => { const y = y0 + i * row, a = T(ends[i]), b = T(ends[i + 1]), hue = HUES[i]; ctx.fillStyle = g.phase(hue, 0.3); ctx.fillRect(Math.min(a, b), y - lift, Math.abs(b - a), 2 * lift); if (Math.abs(b - a) > 3) g.arrow(a, y, b, y, g.phase(hue), 3, 13); g.dash([b, y], [b, y + row - (i < 2 ? 0 : row * 0.45)], g.dim); if (wide) label(g, `${t} ${S[i] > 0 ? "+" : ""}${num(S[i])}`, x0, y - lift - 9, { size: 14, color: g.ink }); else label(g, (S[i] > 0 ? "+" : "") + num(S[i]), (a + b) / 2, y + 5, { size: 13, align: "center", color: g.ink }); });
      const ye = y0 + 3 * row - row * 0.45, xe = T(Q); g.glow(xe, ye, 26, Q ? 0.25 : 0.75, 1); g.dot(xe, ye, 5, g.ink); label(g, Q ? `misses by ${num(Q)}` : "back at 0", Math.max(x0 + 45, Math.min(x1 - 45, xe)), ye + 24, { size: 15, align: "center", color: g.ink });
    } else { // reach in every direction: r(n)² = Σ (arrow · n)²
      const t = (B.a + B.c) / 2, m = (0.72 * box) / Math.sqrt(t), pa = balance(P), pts = [], ref = []; for (let i = 0; i < 180; i++) { const q = (i * Math.PI) / 90, c = Math.cos(q), d = Math.sin(q), r = m * Math.sqrt(Math.max(0, pa.a * c * c + 2 * pa.b * c * d + pa.c * d * d)); pts.push([cx + r * c, cy - r * d]); }
      ctx.save(); ctx.setLineDash([4, 6]); g.ring(cx, cy, 0.72 * box, g.dim, 1); ctx.restore(); g.fill(pts, g.phase(B.gap ? 0.25 : 0.75, 0.12)); g.line(pts, g.phase(B.gap ? 0.25 : 0.75), 2.5, true);
      const cols = [["left and right", B.a], ["up and down", B.c], ["leaning", B.b]], big = Math.max(B.a, B.c, 1), row = wide ? h * 0.17 : Math.min(40, (h - y0 - 10) / 3.1);
      cols.forEach(([t, v], i) => { const y = y0 + i * row, a = x0 + (i === 2 ? (x1 - x0) / 2 : 0), L = (v / big) * (x1 - x0) * (i === 2 ? 0.5 : 1); g.line([[x0, y], [x1, y]], g.faint, 1); g.line([[a, y], [a + L, y]], B.gap ? g.ink : g.phase(0.75), 5); g.text(`${t}: ${num(v)}`, x0, y - 11, { size: 14, color: g.ink }); });
    }
    P.forEach(([x, y], i) => { g.arrow(cx, cy, X(x), Y(y), g.ink, 2.5, 13); if (i === s.hold) g.ring(X(x), Y(y), 15, g.dim, 1); const r = Math.hypot(x, y) || 1; label(g, String(i), X(x + (x / r) * 0.85), Y(y + (y / r) * 0.85) + 5, { size: 14, align: "center", color: g.ink }); });
  },
  read: (s) => s.view === "areas" ? [["Six areas", s.p.map(num).join(", ")], ["Sum of the three products", num(s.Q), s.Q ? "wrong" : "still"]] : [["Imbalance score", num(s.B.gap), s.B.gap ? "moves" : "still"], ["Perfect balance", "0"]],
  say: (s) => s.view === "areas" ? (s.Q ? `You changed one area by hand and the walk no longer returns to zero. No four arrows on this page could have these six areas.` : "Drag any arrow tip. All six areas change, yet the three products always walk back to exactly zero. The areas are never free.") : s.B.gap ? "The coloured outline shows how strongly the arrows reach in each direction. It bulges, so some directions get more than others. Drag the tips to round it out." : "Perfectly balanced. The outline is a true circle, so these arrows treat every direction alike.",
};
