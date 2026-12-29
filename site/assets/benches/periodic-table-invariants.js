// Mirror curves round an m × n grid of dots: a line runs diagonally, bounces off the frame and off any small mirrors,
// until it closes. With no mirrors the number of separate loops is the greatest common divisor of m and n.
import { still } from "./_g4.js";
export const gcd = (a, b) => (b ? gcd(b, a % b) : a);
export function loops(m, n, mirrors = new Map()) { // points (x, y) with x + y odd, in [0, 2m] × [0, 2n]
  const seen = new Set(), out = [];
  for (let x = 0; x <= 2 * m; x++) for (let y = 0; y <= 2 * n; y++) if ((x + y) % 2) for (const [a, b] of [[1, 1], [1, -1], [-1, 1], [-1, -1]]) {
    let p = x, q = y, dx = a, dy = b; if (p + dx < 0 || p + dx > 2 * m || q + dy < 0 || q + dy > 2 * n || seen.has([p, q, dx, dy].join())) continue;
    const path = [];
    for (;;) { const k = [p, q, dx, dy].join(); if (seen.has(k)) break; seen.add(k); path.push([p, q]); p += dx; q += dy; seen.add([p, q, -dx, -dy].join()); const w = mirrors.get(p + "," + q); if (p === 0 || p === 2 * m || w === "v") dx = -dx; if (q === 0 || q === 2 * n || w === "h") dy = -dy; }
    out.push(path);
  }
  return out;
}
const redo = (s) => { s.loops = loops(s.m, s.n, s.mirrors); s.age = still() ? 99 : 0; }, set = (m, n, w) => (s) => { s.set("m", m); s.set("n", n); s.mirrors = new Map(w); redo(s); }, size = (s) => { s.mirrors = new Map(); redo(s); };

export default {
  live: true,
  controls: [
    { type: "button", label: "One line, 3 by 4", act: set(3, 4) }, { type: "button", label: "Two loops, 6 by 4", act: set(6, 4) }, { type: "button", label: "Five loops, 5 by 5", act: set(5, 5) },
    { id: "m", label: "Dots across", min: 1, max: 12, step: 1, value: 6, act: size }, { id: "n", label: "Dots up", min: 1, max: 12, step: 1, value: 4, act: size },
  ],
  init(s) { s.mirrors = new Map(); redo(s); s.age = 4; },
  down(s) { if (!s.f) return; const { ox, oy, u } = s.f, x = (s.pointer.x - ox) / u, y = (oy - s.pointer.y) / u; let best = null, d = 1.2; for (let i = 1; i < 2 * s.m; i++) for (let j = 1; j < 2 * s.n; j++) if ((i + j) % 2) { const q = Math.hypot(i - x, j - y); if (q < d) { d = q; best = i + "," + j; } }
    if (best) { const w = s.mirrors.get(best); w === "v" ? s.mirrors.set(best, "h") : w ? s.mirrors.delete(best) : s.mirrors.set(best, "v"); redo(s); } },
  draw(g, s) {
    const { w, h, ctx } = g, { m, n } = s, u = Math.min((w - 40) / (2 * m), (h - 74) / (2 * n)), ox = w / 2 - m * u, oy = h / 2 - 8 + n * u, P = ([x, y]) => [ox + x * u, oy - y * u]; s.f = { ox, oy, u }; s.age += g.dt;
    g.line([[0, 0], [2 * m, 0], [2 * m, 2 * n], [0, 2 * n]].map(P), "rgba(200,190,215,.3)", 1, true);
    const wide = Math.max(1.6, Math.min(5, u * 0.13)), total = s.loops.length;
    s.loops.forEach((path, k) => {
      const L = path.length, hue = total === 1 ? 0.12 : k / total, mid = path.map((p, i) => { const q = path[(i + 1) % L]; return P([(p[0] + q[0]) / 2, (p[1] + q[1]) / 2]); }), corner = path.map(P), bent = path.map((p, i) => { const a = path[(i + L - 1) % L], b = path[(i + 1) % L]; return a[0] + b[0] !== 2 * p[0] || a[1] + b[1] !== 2 * p[1]; });
      const drawn = g.clamp((s.age * (14 + L / 4)) / L) * L, trace = () => { ctx.beginPath(); ctx.moveTo(...mid[0]); for (let i = 1; i <= Math.min(L, Math.ceil(drawn)); i++) { const c = corner[i % L], e = mid[i % L]; bent[i % L] ? ctx.quadraticCurveTo(...c, ...e) : ctx.lineTo(...e); } };
      ctx.lineCap = ctx.lineJoin = "round"; trace(); ctx.strokeStyle = g.phase(hue, 0.16); ctx.lineWidth = wide * 4; ctx.stroke(); trace(); ctx.strokeStyle = g.phase(hue, 0.95); ctx.lineWidth = wide; ctx.stroke();
      const v = drawn < L ? drawn : (g.t * 7) % L, i = Math.floor(v) % L, f = v - Math.floor(v), a = mid[i], c = corner[(i + 1) % L], b = mid[(i + 1) % L], q = bent[(i + 1) % L], x = q ? (1 - f) ** 2 * a[0] + 2 * f * (1 - f) * c[0] + f * f * b[0] : g.lerp(a[0], b[0], f), y = q ? (1 - f) ** 2 * a[1] + 2 * f * (1 - f) * c[1] + f * f * b[1] : g.lerp(a[1], b[1], f); g.glow(x, y, 26, hue, 1); g.dot(x, y, wide * 0.9, g.ink);
    });
    for (let i = 0; i < m; i++) for (let j = 0; j < n; j++) g.dot(...P([2 * i + 1, 2 * j + 1]), Math.max(1.8, Math.min(5, u * 0.12)), g.ink);
    for (const [k, t] of s.mirrors) { const [x, y] = k.split(",").map(Number), d = 0.8; g.line(t === "v" ? [P([x, y - d]), P([x, y + d])] : [P([x - d, y]), P([x + d, y])], g.ink, Math.max(3, u * 0.12)); }
    g.text(s.mirrors.size ? "Tap a mirror to turn it, then to remove it" : "Tap between two dots to place a mirror", w / 2, h - 12, { align: "center" });
  },
  read: (s) => [["Separate loops", s.loops.length, "moves"], [`Largest number dividing ${s.m} and ${s.n}`, gcd(s.m, s.n)], ["Mirrors", s.mirrors.size]],
  say: (s) => { const k = s.loops.length, d = gcd(s.m, s.n); return s.mirrors.size ? `With ${s.mirrors.size === 1 ? "a small mirror" : `${s.mirrors.size} small mirrors`} inside, the grid now makes ${k === 1 ? "one single line" : `${k} loops`}. Without mirrors it was ${d}. One mirror can join lines or split them.` : k === 1 ? `One unbroken line goes round every dot, because no number above 1 divides both ${s.m} and ${s.n}.` : `The pen must lift: this grid needs ${k} separate loops, because ${d} is the largest number that divides both ${s.m} and ${s.n}.`; },
};
