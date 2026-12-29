// The agreement table of five arrows, each entry raised to a power k. The test adds the diagonal and takes
// away the ten neighbour cells; below zero means no nonnegative arrows could have made the table.
import { still, label, ease } from "./_g3.js";

export const ARROWS = [[1, 0, 0], [1, 1, -1], [0, 1, 0], [0, 1, 1], [1, 0, 1]], TABLE = ARROWS.map((a) => ARROWS.map((b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2]));
export const sign = (i, j) => (i !== j && TABLE[i][j] ? -1 : 1); // −1 on the ten neighbour cells
export const price = (k) => TABLE.flatMap((r, i) => r.map((v, j) => sign(i, j) * v ** k)).reduce((a, b) => a + b, 0);
const outer = (v, c = 1) => v.map((a) => v.map((b) => c * a * b));
// Six tables, each plainly made from nonnegative arrows, that add up to the squared table.
export const PIECES = [[0, 5, 0, 1, 1].map((d, i, a) => a.map((_, j) => (i === j ? d : 0))), outer([0, 0, 0, 1, 1]), outer([1, 2, 0, 0, 0], 0.5), outer([0, 2, 1, 0, 0], 0.5), outer([0, 0, 1, 2, 0], 0.5), outer([1, 0, 0, 0, 2], 0.5)];

export default {
  live: true,
  controls: [
    { id: "k", label: "Power applied to every entry", min: 1, max: 4, step: 1, value: 1, act: (s) => { if (s.k !== 2) s.set("open", false); } },
    { type: "button", label: "Square the table", act: (s) => s.set("k", 2) },
    { type: "toggle", id: "open", label: "Take the squared table apart", value: false, act: (s) => { if (s.open) s.set("k", 2); } },
  ],
  init(s) { s.v = TABLE.map((r) => [...r]); s.lift = 0; s.needle = -1; s.pile = 1; s.age = 0; },
  draw(g, s) {
    const { w, h, ctx } = g, wide = w > 540, k = still() ? 1 : Math.min(1, g.dt * 6); s.lift += ((s.open ? 1 : 0) - s.lift) * (still() ? 1 : Math.min(1, g.dt * 3.5)); if (s.lift < 0.002 && !s.open) s.lift = 0; const L = s.lift;
    s.v.forEach((r, i) => r.forEach((_, j) => { r[j] += (TABLE[i][j] ** s.k - r[j]) * k; })); const show = Math.sin(Math.min(1, L) * Math.PI / 2);
    // Table, tilting back into a stack of layers when it is taken apart.
    const side = wide ? Math.min(w * 0.44, h * 0.66) : Math.min(w * 0.72, h * 0.42), cell = side / 5, ox = wide ? w * 0.05 + side / 2 : w / 2, oy = wide ? h * 0.52 : h * 0.05 + side / 2 + 14 + 0.14 * side * show, tx = (x, y, z) => { const u = x * (1 - 0.32 * show) + y * 0.42 * show, v = y * (1 - 0.66 * show) - x * 0.1 * show; return [ox + u, oy + v - z]; };
    const layer = (A, z, alpha, solo) => { for (let i = 0; i < 5; i++) for (let j = 0; j < 5; j++) { const x = (j - 2.5) * cell, y = (i - 2.5) * cell, e = cell * 0.06, P = [[x + e, y + e], [x + cell - e, y + e], [x + cell - e, y + cell - e], [x + e, y + cell - e]].map(([a, b]) => tx(a, b, z)), v = A[i][j], plus = sign(i, j) > 0, hue = plus ? 0 : 0.5;
        g.fill(P, v > 0.01 ? g.phase(hue, alpha * Math.min(0.9, 0.24 + 0.16 * Math.sqrt(v))) : `rgba(200,190,215,${0.05 * alpha})`); g.line(P, v > 0.01 ? g.phase(hue, alpha * 0.9) : `rgba(200,190,215,${0.16 * alpha})`, 1, true); const c = tx(x + cell / 2, y + cell / 2, z);
        if (v > 0.01 && solo) { if (v > 1.2) g.glow(c[0], c[1], cell * Math.min(1, 0.45 + 0.09 * Math.sqrt(v)), hue, 0.55); label(g, String(Math.round(v)), c[0], c[1] + 6, { size: Math.min(24, cell * 0.36), mono: true, align: "center", color: g.ink }); } else if (v > 0.01 && show > 0.6) g.text(v === 0.5 ? "½" : v, c[0], c[1] + 5, { size: v === 0.5 ? 16 : 13, mono: v !== 0.5, align: "center", color: g.ink }); } };
    const rise = Math.min(side * 0.27, (h * (wide ? 0.62 : 0.4)) / 6.2); if (L < 0.03) layer(s.v, 0, 1, true); else PIECES.forEach((A, i) => layer(A, (i - 2.5) * rise * show, 0.92, false));
    label(g, L > 0.5 ? wide ? "six honest pieces that add up to the squared table" : "six honest pieces, one sum" : s.k === 1 ? "how much each pair of arrows agrees" : `every entry to the power ${s.k}`, wide ? ox : w / 2, wide ? 26 : 20, { size: 14, align: "center" });
    // Two piles of unit blocks: what the test adds, and what it takes away.
    const plus = TABLE.reduce((a, r, i) => a + r[i] ** s.k, 0), minus = 10, bx = wide ? w * 0.68 : w * 0.3, by = wide ? h * 0.8 : h - 56, room = wide ? h * 0.56 : by - (oy + side / 2) - 26, gapx = wide ? w * 0.18 : w * 0.4, cols = s.k > 3 ? 10 : s.k > 2 ? 6 : wide ? 3 : 5; s.pile += (plus - s.pile) * k; const q = Math.min(wide ? w * 0.14 / cols : w * 0.3 / cols, room / Math.max(2, Math.ceil(Math.max(plus, minus) / cols)));
    [[Math.round(s.pile), 0, "adds", bx], [minus, 0.5, "takes away", bx + gapx]].forEach(([n, hue, t, x]) => { for (let i = 0; i < n; i++) { const c = i % cols, r = Math.floor(i / cols), a = x + (c - cols / 2) * q, b = by - (r + 1) * q; ctx.fillStyle = g.phase(hue, 0.62); ctx.fillRect(a + 0.6, b + 0.6, q - 1.4, q - 1.4); if (q > 9) { ctx.strokeStyle = g.phase(hue); ctx.lineWidth = 1; ctx.strokeRect(a + 1, b + 1, q - 2.4, q - 2.4); } } g.line([[x - cols * q / 2 - 6, by + 1], [x + cols * q / 2 + 6, by + 1]], g.ink, 1.5); label(g, `${t} ${n}`, x, by + 22, { size: 14, align: "center", color: g.ink }); });
    const p = price(s.k); label(g, `test result ${p > 0 ? "+" : "−"}${Math.abs(p)}`, bx + gapx / 2, by + (wide ? 56 : 46), { size: wide ? 21 : 18, align: "center", color: p < 0 ? g.phase(0.25) : g.phase(0.75), weight: 600 });
  },
  read: (s) => { const p = price(s.k); return [["Test result", `${p > 0 ? "+" : "−"}${Math.abs(p)}`, p < 0 ? "wrong" : "still"], ["An honest table must give", "0 or more"], ["Squared table is honest", s.open ? "shown by six pieces" : "take it apart to see"]]; },
  say: (s) => s.open ? "The squared table falls into six simple tables, and each one comes from arrows with no negative numbers. That is what makes it honest. The original table cannot be split this way." : s.k === 1 ? "The table has no negative entries and looks harmless. But the test adds nine blocks and takes away ten, so it falls below zero: no arrows with only nonnegative numbers could have made this table." : s.k === 2 ? "Squaring grows the diagonal but leaves the ones alone. Now the test gives +9 and the flaw is gone. For another table in this study, the same squaring exposes a hidden flaw instead." : "Higher powers push the test further up. The ten neighbour cells stay at one while the diagonal keeps growing.",
};
