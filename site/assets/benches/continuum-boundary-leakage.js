// A triangle of points coloured 0, 1, 2 with one rule on each side. Rooms with all three colours are always odd in number.
// Doors are 0–1 edges; each room has none, one or two, so a light sent in either leaves or stops in a three-coloured room.
export const allowed = (i, j, n) => (i === 0 && j === 0 ? [0] : i === n ? [1] : j === n ? [2] : j === 0 ? [0, 1] : i === 0 ? [0, 2] : i + j === n ? [1, 2] : [0, 1, 2]);
export const rooms = (n) => { const out = []; for (let i = 0; i < n; i++) for (let j = 0; i + j < n; j++) { out.push([[i, j], [i + 1, j], [i, j + 1]]); if (i + j < n - 1) out.push([[i + 1, j + 1], [i, j + 1], [i + 1, j]]); } return out; };
export const full = (col, r) => new Set(r.map(([i, j]) => col[i][j])).size === 3;
export const tally = (col, n) => rooms(n).filter((r) => full(col, r)).length;
export const blank = (n, pick) => Array.from({ length: n + 1 }, (_, i) => Array.from({ length: n + 1 - i }, (_, j) => pick(allowed(i, j, n), i, j)));
export function beams(col, n) { // follow a light from every door on the bottom side
  const key = (a, b) => [a, b].map((p) => p.join()).sort().join(";"), at = new Map(), list = rooms(n);
  list.forEach((r, k) => { for (let e = 0; e < 3; e++) { const a = r[e], b = r[(e + 1) % 3]; if (col[a[0]][a[1]] + col[b[0]][b[1]] === 1) { const q = key(a, b); at.has(q) ? at.get(q).push(k) : at.set(q, [k]); } } });
  const doors = new Map(); at.forEach((ks, q) => ks.forEach((k) => doors.set(k, [...(doors.get(k) || []), q]))); const mid = (q) => { const [a, b] = q.split(";").map((t) => t.split(",").map(Number)); return [(a[0] + b[0]) / 2, (a[1] + b[1]) / 2]; }, out = [];
  for (let i = 0; i < n; i++) { let q = key([i, 0], [i + 1, 0]), room = at.get(q)?.[0], path = [mid(q)]; if (room == null) continue;
    for (;;) { const r = list[room], next = doors.get(room).find((x) => x !== q); path.push([(r[0][0] + r[1][0] + r[2][0]) / 3, (r[0][1] + r[1][1] + r[2][1]) / 3]); if (!next) { out.push({ path, stops: true }); break; } q = next; path.push(mid(q)); room = at.get(q).find((k) => k !== room); if (room == null) { out.push({ path, stops: false }); break; } } }
  return out;
}
const HUE = [0, 0.5, 0.75], rnd = (a) => a[Math.floor(Math.random() * a.length)];
const update = (s) => { s.rooms = rooms(s.n); s.lit = s.rooms.filter((r) => full(s.col, r)); s.paths = beams(s.col, s.n); s.count = s.lit.length; };
const scatter = (s) => { s.broken = false; s.col = blank(s.n, rnd); update(s); };
const regions = (s) => { s.broken = false; const n = s.n; for (let go = 0; go < 12; go++) { const w = 7 * Math.random(); s.col = blank(n, (ok, i, j) => { const v = [n - i - j, i, j].map((x, k) => x + n * 0.2 * Math.sin(i * 0.9 + j * (0.5 + 0.3 * k) + w + 2 * k)); return ok.reduce((b, k) => (v[k] > v[b] ? k : b), ok[0]); }); update(s); if (n < 8 || (s.count > 2 && s.count < 8)) break; } };
const paint = (s, first) => { const { x, y } = s.pointer; if (!s.at) return; let best = null, m = s.edge * 0.75; for (let i = 0; i <= s.n; i++) for (let j = 0; i + j <= s.n; j++) { const [a, b] = s.at(i, j), d = Math.hypot(a - x, b - y); if (d < m) { m = d; best = [i, j]; } } if (!best) return;
  const [i, j] = best, ok = s.broken ? [0, 1, 2] : allowed(i, j, s.n); if (first) s.brush = ok[(ok.indexOf(s.col[i][j]) + 1) % ok.length]; if (ok.includes(s.brush) && s.col[i][j] !== s.brush) { s.col[i][j] = s.brush; update(s); } };

export default {
  live: true,
  controls: [
    { id: "n", label: "Rows of rooms", min: 2, max: 24, step: 1, value: 13, act: regions }, { type: "button", label: "Three regions", act: regions }, { type: "button", label: "Random colours", act: scatter },
    { type: "toggle", id: "doors", label: "Send light through the doors", value: true },
    { type: "button", label: "Break a side rule", act: (s) => { s.set("n", 2); s.broken = true; s.col = [[0, 2, 2], [2, 2], [1]]; update(s); } },
  ],
  init: regions, down: (s) => paint(s, true), drag: (s) => paint(s, false),
  draw(g, s) {
    const { w, h, ctx } = g, n = s.n, side = Math.min(w - 44, (h - 70) / 0.866), x0 = (w - side) / 2, y0 = (h + side * 0.866) / 2 + 2, e = (s.edge = side / n), P = (i, j) => [x0 + (i + j / 2) * e, y0 - j * e * 0.866]; s.at = P;
    for (const r of s.rooms) { const c = r.map(([i, j]) => s.col[i][j]), p = r.map(([i, j]) => P(i, j)); if (new Set(c).size === 1) g.fill(p, g.phase(HUE[c[0]], 0.13)); }
    ctx.beginPath(); for (const [a, b, c] of s.rooms) { const [p, q, r] = [P(...a), P(...b), P(...c)]; ctx.moveTo(...p); ctx.lineTo(...q); ctx.lineTo(...r); ctx.closePath(); } ctx.strokeStyle = "rgba(200,190,215,.2)"; ctx.lineWidth = 1; ctx.stroke();
    const beat = 0.75 + 0.25 * Math.sin(g.t * 3);
    for (const r of s.lit) { const p = r.map(([i, j]) => P(i, j)), cx = (p[0][0] + p[1][0] + p[2][0]) / 3, cy = (p[0][1] + p[1][1] + p[2][1]) / 3; g.fill(p, `rgba(243,236,223,${0.7 + 0.25 * beat})`); g.glow(cx, cy, e * 1.5 + 12, 0.12, (s.count > 9 ? 0.14 : 0.5) * beat); }
    if (s.doors) for (const { path, stops } of s.paths) { const pts = path.map(([i, j]) => P(i, j)); g.line(pts, `rgba(243,236,223,${stops ? 0.6 : 0.24})`, stops ? 1.6 : 1.1); const L = pts.length - 1, u = (g.t * 7) % (L + 5); for (let k = 0; k < 5; k++) { const v = u - k * 0.35; if (v < 0 || v > L) continue; const i = Math.min(L - 1, Math.floor(v)), f = v - i; g.glow(g.lerp(pts[i][0], pts[i + 1][0], f), g.lerp(pts[i][1], pts[i + 1][1], f), 15 - 2 * k, 0.12, 0.9 - 0.17 * k); } }
    const r = Math.max(2.4, Math.min(9, e * 0.17)); for (let i = 0; i <= n; i++) for (let j = 0; i + j <= n; j++) { const [x, y] = P(i, j), q = HUE[s.col[i][j]]; g.glow(x, y, r * 3, q, 0.5); g.dot(x, y, r, g.phase(q)); }
    const tag = (t, x, y, a) => g.text(t, x, y, { align: a, size: 13 }); if (w > 520) { ctx.save(); ctx.translate(x0 + side / 4 - 26, y0 - side * 0.433 - 8); ctx.rotate(-Math.PI / 3); tag("no violet here", 0, 0, "center"); ctx.restore(); ctx.save(); ctx.translate(x0 + side * 0.75 + 26, y0 - side * 0.433 - 8); ctx.rotate(Math.PI / 3); tag("no orange here", 0, 0, "center"); ctx.restore(); } tag(s.broken ? "a point here breaks the rule" : "no teal along the bottom", w / 2, y0 + 24, "center");
  },
  read: (s) => [["Rooms with all three colours", s.count, s.count % 2 ? "moves" : "wrong"], ["Odd or even", s.count % 2 ? "odd" : "even"], ["Lights in by the bottom", s.paths.length], ["Lights that never leave", s.paths.filter((p) => p.stops).length]],
  say: (s) => s.broken && s.count ? `With the side rules switched off the count can be odd or even. Right now it is ${s.count}.` : s.broken ? "One teal point on the bottom side breaks the rule, and the guarantee goes with it: no room needs to show all three colours." : `Repaint any point the side rules allow. ${s.count === 1 ? "One room shows" : `${s.count} rooms show`} all three colours, and that number stays odd whatever you do${s.doors ? ". At least one light always gets stuck in such a room" : ""}.`,
};
