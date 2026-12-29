// Two 4 by 4 multiplication tables. For all 64 triples compare (a·b)·c with a·(b·c).
// Pairwise tallies (tableStats) agree for both tables; the count over triples does not: 64 against 32.
import { again, ease, box, TAU } from "./_g1.js";
export const A = [[0, 1, 2, 3], [1, 2, 3, 0], [2, 3, 0, 1], [3, 0, 1, 2]], B = [[0, 1, 3, 2], [1, 0, 2, 3], [3, 2, 0, 1], [2, 3, 1, 0]];
export const both = (m, a, b, c) => [m[m[a][b]][c], m[a][m[b][c]]];
export function agreeing(m) { let n = 0; for (let i = 0; i < 64; i++) { const [p, q] = both(m, i >> 4, (i >> 2) & 3, i & 3); if (p === q) n++; } return n; }
// Is it symmetric, does each row and column hold every symbol once, and how often do a, b, a·b coincide?
export function tableStats(m) {
  const R = [0, 1, 2, 3], full = (l) => new Set(l).size === 4, hist = [0, 0, 0, 0, 0];
  for (const a of R) for (const b of R) { const c = m[a][b]; hist[a === b && a === c ? 0 : a === b ? 1 : a === c ? 2 : b === c ? 3 : 4]++; }
  return { symmetric: R.every((a) => R.every((b) => m[a][b] === m[b][a])), latin: R.every((a) => full(m[a]) && full(R.map((b) => m[b][a]))), hist };
}
const T = { A, B }, abc = (i) => [i >> 4, (i >> 2) & 3, i & 3], hue = (k) => k / 4;
const next = (s, bad) => { for (let k = 1; k <= 64; k++) { const i = (s.pick + k * 5) % 64, [p, q] = both(T[s.table], ...abc(i)); if (!bad || p !== q) { s.pick = i; break; } } };

export default {
  live: true,
  controls: [
    { id: "table", type: "choice", label: "Table", options: [["A", "Table A"], ["B", "Table B"]], value: "B" },
    { type: "button", label: "Next failure", act: (s) => { if (s.table === "A") s.set("table", "B"); next(s, true); s.auto = false; } },
    { type: "button", label: "Another triple", act: (s) => { next(s, false); s.auto = false; } },
  ],
  init(s) { s.pick = 11; s.yaw = 0.3; s.pitch = 0.3; s.auto = true; s.clock = 0; s.lit = Array.from({ length: 64 }, (_, i) => { const [p, q] = both(B, ...abc(i)); return p === q ? 1 : 0; }); },
  draw(g, s) {
    const { w, h } = g, wide = w > 560, m = T[s.table]; s.clock += g.dt; if (s.auto && s.clock > 3) { s.clock = 0; next(s, s.table === "B" && Math.random() < 0.6); } if (!s.pointer.down) s.yaw += g.dt * 0.09;
    const cx = wide ? w * 0.33 : w / 2, cy = wide ? h * 0.5 : h * 0.33, size = wide ? Math.min(w * 0.13, h * 0.17) : Math.min(w * 0.165, h * 0.115), P = g.view3(cx, cy, size, s.yaw, s.pitch, 14);
    const at = (a, b, c) => P([a - 1.5, 1.5 - b, c - 1.5]), R = [0, 1, 2, 3], [a, b, c] = abc(s.pick);
    for (const i of R) for (const j of R) { g.line([at(i, j, 0), at(i, j, 3)], "rgba(200,190,215,.1)", 1); g.line([at(i, 0, j), at(i, 3, j)], "rgba(200,190,215,.1)", 1); g.line([at(0, i, j), at(3, i, j)], "rgba(200,190,215,.1)", 1); }
    s.pts = Array.from({ length: 64 }, (_, i) => [...at(...abc(i)), i]).sort((p, q) => p[2] - q[2]);
    for (const [x, y, z, i] of s.pts) {
      const [p, q] = both(m, ...abc(i)), k = (s.lit[i] = ease(s.lit[i], p === q ? 1 : 0, g.dt, 3 + (i % 7))), near = 1 + z * 0.09, r = size * 0.1 * near;
      if (k > 0.02) { g.glow(x, y, size * 0.6 * near, hue(p), k); g.dot(x, y, r * k, g.ink); }
      if (k < 0.98) for (const [j, v] of [[0, p], [1, q]]) { g.ctx.beginPath(); g.ctx.arc(x, y, r * 1.1, j * Math.PI + 0.25, (j + 1) * Math.PI - 0.25); g.ctx.strokeStyle = g.phase(hue(v), 0.85 * (1 - k)); g.ctx.lineWidth = 1.8; g.ctx.stroke(); }
      if (i === s.pick) { g.ring(x, y, size * 0.3, g.ink, 2); s.mark = [x, y]; }
    }
    // the table and the two routes through it
    const [L, D] = both(m, a, b, c), ab = m[a][b], bc = m[b][c], c0 = wide ? Math.min(34, w * 0.045, (h * 0.45 - 34) / 4) : Math.min(25, w * 0.075), tx = wide ? w * 0.67 : 20, ty = wide ? h * 0.13 : h - 4 * c0 - 26;
    for (const i of R) for (const j of R) { const v = m[i][j], x = tx + j * c0, y = ty + i * c0, u = (i === a && j === b) || (i === ab && j === c) || (i === b && j === c) || (i === a && j === bc); box(g, x + 1.5, y + 1.5, c0 - 3, c0 - 3, 5, g.phase(hue(v), u ? 0.8 : 0.24), u ? g.ink : null, 1.5); g.text(String(v), x + c0 / 2, y + c0 / 2 + 5, { size: 14, mono: true, align: "center", color: g.ink }); }
    g.text(`Table ${s.table}`, tx + 2, ty - 9, { size: 14 });
    const rx = wide ? tx : tx + 4 * c0 + 22, k = Math.min(1, s.clock / 1.6), step = Math.min(wide ? 38 : 34, (w - rx - 14) / 4.3), chip = (x, y, v, on = 1) => { g.glow(x, y, 25, hue(v), 0.75 * on); g.text(String(v), x, y + 6, { size: 18, mono: true, align: "center", color: `rgba(243,236,223,${0.15 + 0.85 * on})` }); };
    [[`(${a}·${b})·${c}`, ab, L], [`${a}·(${b}·${c})`, bc, D]].forEach(([f, mid, end], i) => { const y = (wide ? h * 0.58 : ty + 17) + i * (wide ? 62 : c0 * 2.3), o1 = g.clamp(k * 3), o2 = g.clamp(k * 3 - 1.4);
      g.text(f, rx, y - (wide ? 12 : 4), { size: 15, mono: true, color: g.ink }); const yy = y + (wide ? 12 : 18); g.text("goes to", rx, yy + 5, { size: 13 }); const x = rx + 62; chip(x, yy, mid, o1); g.arrow(x + 16, yy, x + 16 + step * 0.8 * Math.max(o2, 0.01), yy, g.dim, 1.5, 7); if (o2 > 0.05) chip(x + step * 0.8 + 34, yy, end, o2); });
    if (wide) g.text(L === D ? "Same ending: it lights up." : "Two endings: it stays dark.", rx, h * 0.58 + 118, { size: 14, color: g.ink });
  },
  down(s) { let best = 18, hit = -1; for (const [x, y, , i] of s.pts || []) { const d = Math.hypot(x - s.pointer.x, y - s.pointer.y); if (d < best) { best = d; hit = i; } } if (hit >= 0) { s.pick = hit; s.auto = false; s.clock = 0; } },
  drag(s, g, dx, dy) { s.yaw += dx * 0.01; s.pitch = g.clamp(s.pitch + dy * 0.01, -1.2, 1.2); },
  read: (s) => [["Triples where brackets do not matter", `${agreeing(T[s.table])} of 64`, s.table === "A" ? "still" : "wrong"], ["Tests on pairs", "same for A and B"]],
  say(s) { const [a, b, c] = abc(s.pick), [p, q] = both(T[s.table], a, b, c); return s.table === "A" ? "In table A all 64 triples light up: the brackets never matter. Switch to table B, which gives the same result on every pairwise tally used here." : p === q ? "This triple agrees, but half the cube is dark. In table B the brackets matter for 32 of the 64 triples, and no pairwise tally used here shows it." : `(${a}·${b})·${c} lands on ${p}, but ${a}·(${b}·${c}) lands on ${q}. You need all three symbols to catch it: half of table B's triples fail this way.`; },
};
