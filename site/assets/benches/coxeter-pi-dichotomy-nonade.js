// Every finite mirror pattern that does not split, up to size 24. Each tile walks a dial by the pattern's
// widest gap; it closes only when that gap is a fraction of a turn. The large figure is the pattern's
// arrows, built by reflecting in its mirrors and seen along its most symmetric plane.
import { TAU, DEG, dot, unit, walk, closes, still, label } from "./_g3.js";
import { PHI } from "../math.js";

// 4cos² of the widest gap, and the neighbour angle.
export function gap4(type, n) {
  if (type === "I") return 4 * Math.cos(Math.PI / (2 * n)) ** 2;
  if (type === "A") { const h = Math.floor((n + 1) / 2); return (2 * (n + 1)) / (h * (n + 1 - h)); }
  if (type === "B" || type === "D") return 8 / n;
  return { E6: 3 / 2, E7: 4 / 3, E8: 2, F4: (2 + Math.SQRT2) ** 2 / 4, H3: (8 + 4 * PHI) / 5, H4: (2 + 3 * PHI) / 2 }[type + n];
}
export const gapAngle = (t, n) => Math.acos(Math.sqrt(gap4(t, n)) / 2);
export const neighbour = (t, n) => (t === "I" ? Math.PI / n : t === "B" || t === "F" ? Math.PI / 4 : t === "H" ? Math.PI / 5 : Math.PI / 3);
const links = (t, n) => { // which mirrors meet at angle π/m with m > 2
  if (t === "I") return [[0, 1, n]]; const L = []; if (t === "D" || t === "E") { for (let i = 0; i < n - 2; i++) L.push([i, i + 1, 3]); L.push([t === "D" ? n - 3 : 2, n - 1, 3]); return L; }
  for (let i = 0; i < n - 1; i++) L.push([i, i + 1, 3]); if (t === "B" || t === "H") L[0][2] = t === "B" ? 4 : 5; if (t === "F") L[1][2] = 4; return L; };
export function arrows(t, n) { // unit arrows perpendicular to every mirror, and the two directions of the symmetric plane
  const d = t === "I" ? 2 : n, G = Array.from({ length: d }, (_, i) => Array.from({ length: d }, (_, j) => +(i === j))); for (const [i, j, m] of links(t, n)) G[i][j] = G[j][i] = -Math.cos(Math.PI / m);
  const S = []; for (let i = 0; i < d; i++) { const v = Array(d).fill(0); for (let j = 0; j < i; j++) v[j] = (G[i][j] - dot(S[j], v)) / S[j][j]; v[i] = Math.sqrt(1 - dot(v, v)); S.push(v); }
  const seen = new Map(), out = [], put = (v) => { const k = v.map((x) => Math.round(x * 1e4) + 0).join(); if (!seen.has(k)) { seen.set(k, 1); out.push(v); } }; S.forEach(put);
  for (let i = 0; i < out.length && out.length < 3000; i++) for (const s of S) { const c = 2 * dot(out[i], s); if (Math.abs(c) > 1e-9) put(out[i].map((x, k) => x - c * s[k])); }
  let c = Array(d).fill(1); for (let it = 0; it < 4000; it++) c = unit(c.map((x, i) => 3 * x - dot(G[i], c))); // slowest mode of the diagram
  const side = Array(d).fill(-1); side[0] = 0; for (let it = 0; it < d; it++) for (const [i, j] of links(t, n)) { if (side[i] >= 0) side[j] = 1 - side[i]; else if (side[j] >= 0) side[i] = 1 - side[j]; }
  const half = (k) => { const b = c.map((x, i) => (side[i] === k ? x : 0)), y = Array(d).fill(0); for (let i = 0; i < d; i++) { let q = b[i]; for (let j = 0; j < i; j++) q -= S[i][j] * y[j]; y[i] = q / S[i][i]; } return y; }; // the vector with <y, S_i> = b_i
  const p = unit(half(0)), r = half(1), a = dot(p, r); return { V: out, p, q: unit(r.map((x, i) => x - a * p[i])) };
}
const names = (cols) => [["A", 3], ["B", 3], ["D", 4], ["I", 3]].flatMap(([t, from], row) => Array.from({ length: cols - from + 3 }, (_, i) => ({ t, n: from + i, col: from + i - 3, row }))).concat([["E", 6], ["E", 7], ["E", 8], ["F", 4], ["H", 3], ["H", 4]].map(([t, n], i) => ({ t, n, col: i * (cols > 14 ? 3 : 2), row: 4 })));
const title = (o) => (o.t === "I" ? `flat, ${o.n} mirrors` : `${o.t}${o.n}`), good = (o) => closes(gapAngle(o.t, o.n)) > 0;
function choose(s, t, n) { s.t = t; s.n = n; const { V, p, q } = arrows(t, n); s.P = V.map((v) => [dot(v, p), dot(v, q)]); s.V = V; const top = Math.cos(neighbour(t, n)), seen = new Set(); s.E = [];
  if (V.length < 700) for (let i = 0; i < V.length; i++) for (let j = i + 1; j < V.length; j++) if (Math.abs(dot(V[i], V[j]) - top) < 1e-6) { const k = [s.P[i], s.P[j]].map((x) => x.map((y) => Math.round(y * 500)).join()).sort().join("|"); if (!seen.has(k)) { seen.add(k); s.E.push([s.P[i], s.P[j]]); } }
  s.dirt = true; s.w0 = 0; }
const lit = [["A", 3], ["B", 4], ["D", 4], ["A", 7], ["B", 8], ["D", 8], ["E", 8]];

export default {
  live: true,
  controls: [
    { type: "button", label: "Next of the seven", act: (s) => { s.k = ((s.k ?? 6) + 1) % 7; choose(s, ...lit[s.k]); } },
    { type: "button", label: "H4, a near miss", act: (s) => choose(s, "H", 4) },
    { type: "button", label: "Any pattern", act: (s) => { const o = s.tiles[Math.floor(Math.random() * s.tiles.length)]; choose(s, o.t, o.n); } },
  ],
  init(s) { s.steps = still() ? 40 : 16; s.w0 = 0; choose(s, "E", 8); },
  down(s) { let b = 26, o = null; for (const q of s.tiles || []) { const d = Math.hypot(q.x - s.pointer.x, q.y - s.pointer.y); if (d < b) { b = d; o = q; } } if (o) choose(s, o.t, o.n); },
  draw(g, s) {
    const { w, h } = g, cols = w > 520 ? 22 : 12, lead = 26, cell = Math.min(34, h * 0.075, (w - 28 - lead) / cols), top = h - 5 * cell - 14, r = cell * 0.38; if (s.cols !== cols) { s.cols = cols; s.tiles = names(cols); }
    if (!still()) { s.steps += g.dt * Math.min(4, 1 + s.steps * 0.12); if (s.steps > 60) s.steps = 60; s.w0 += g.dt * (s.w0 < 8 ? 1.8 : 9); } else s.w0 = 60;
    // The wall of tiles.
    ["A", "B", "D", "flat", ""].forEach((t, i) => t && g.text(t, 14, top + (i + 0.62) * cell, { size: 13 }));
    for (const o of s.tiles) {
      const x = (o.x = 14 + lead + (o.col + 0.5) * cell), y = (o.y = top + (o.row + 0.5) * cell), a = gapAngle(o.t, o.n), end = closes(a), on = o.t === s.t && o.n === s.n, seven = end && o.t !== "I", N = Math.floor(Math.min(s.steps, end || 60)), pts = [];
      for (let k = 0; k <= N; k++) pts.push([x + r * Math.sin(k * a), y - r * Math.cos(k * a)]);
      if (seven) g.glow(x, y, cell * 0.95, a / TAU, 0.5 + 0.12 * Math.sin(g.t * 2 + o.n)); g.line(pts, seven ? g.phase(a / TAU) : end ? g.phase(a / TAU, 0.6) : "rgba(200,190,215,.38)", seven ? 2 : 1); if (on) g.ring(x, y, cell * 0.5, g.ink, 1.5);
      if (o.row === 4) g.text(`${o.t}${o.n}`, x + cell * 0.95, y + 5, { size: 13, align: "center", color: on || seven ? g.ink : g.dim });
    }
    // The chosen pattern and its walk.
    const wide = w > 520, H = top - 8, R = Math.min(H * 0.45, w * (wide ? 0.27 : 0.27)), cx = wide ? w * 0.31 : w * 0.3, cy = H / 2 + 10, m = Math.max(...s.P.map((p) => Math.hypot(...p))), k = R / m, a = gapAngle(s.t, s.n), end = closes(a);
    const dpr = Math.min(2, devicePixelRatio || 1); s.pic ??= document.createElement("canvas"); if (s.dirt || s.pic.R !== R) { // drawn once, then turned
      s.dirt = false; const c = s.pic; c.R = R; c.width = c.height = 2.4 * R * dpr; const x = c.getContext("2d"); x.setTransform(dpr, 0, 0, dpr, 1.2 * R * dpr, 1.2 * R * dpr); x.globalCompositeOperation = "lighter"; x.lineWidth = 0.7; const al = Math.min(0.5, 14 / Math.sqrt(s.E.length + 1) * 0.45) * Math.min(1, R / 170);
      for (const [p, q] of s.E) { x.strokeStyle = g.phase(Math.atan2(p[1] + q[1], p[0] + q[0]) / TAU, al); x.beginPath(); x.moveTo(p[0] * k, p[1] * k); x.lineTo(q[0] * k, q[1] * k); x.stroke(); }
      for (const p of s.P) { x.fillStyle = "rgba(243,236,223,.85)"; x.beginPath(); x.arc(p[0] * k, p[1] * k, s.P.length > 400 ? 1.3 : 2.4, 0, 7); x.fill(); } }
    g.ctx.save(); g.ctx.translate(cx, cy); g.ctx.rotate(still() ? 0 : g.t * 0.05); g.ctx.drawImage(s.pic, -1.2 * R, -1.2 * R, 2.4 * R, 2.4 * R); g.ctx.restore();
    const dr = Math.min(R * 0.72, w * 0.19, (H - 48) / 2), dx = wide ? w * 0.76 : w * 0.79, dy = Math.min(cy + 4, H - dr - 22), p = walk(g, dx, dy, dr, a, end ? s.w0 : Math.min(s.w0, 240), { width: end ? 2.4 : 1, alpha: end ? 1 : 0.55 }); g.glow(p[0], p[1], 15, 0, 0.9); g.dot(p[0], p[1], 2.5, g.ink); g.ring(dx, dy - dr, 5, g.ink, 1.5);
    label(g, title(s), dx, dy - dr - 14, { size: 17, align: "center", color: g.ink }); g.text(end ? `gap closes in ${end}` : "gap never closes", dx, dy + dr + 20, { size: 14, align: "center", color: g.ink });
  },
  read: (s) => { const a = gapAngle(s.t, s.n); return [["Arrows in this pattern", s.V.length.toLocaleString("en")], ["Neighbouring arrows", `${(neighbour(s.t, s.n) * DEG).toFixed(2)}°`, "still"], ["Widest gap", `${(a * DEG).toFixed(3)}°`, closes(a) ? "still" : "moves"]]; },
  say: (s) => s.t === "I" ? `A flat kaleidoscope with ${s.n} mirror lines. Every flat pattern has both angles in step with the circle. Tap other tiles to compare.` : good(s) ? `${s.t}${s.n} is one of just seven patterns beyond the plane whose widest gap divides the circle evenly. In the wall below, the seven glow.` : `${s.t}${s.n}: its neighbouring arrows meet at a tidy angle, but its widest gap never closes up. Outside the plane only the seven glowing tiles manage both.`,
};
