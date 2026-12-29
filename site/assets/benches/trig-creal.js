// A dot steps round a circle by the angle whose cosine is p/q. Beside it, 2cos(n·angle) as an exact
// fraction from whole-number arithmetic: with N_0 = 2, N_1 = 2p, N_(n+1) = 2p·N_n - q²·N_(n-1), it equals N_n / q^n.
import { walk, still, label } from "./_g3.js";

const gcd = (a, b) => { a = a < 0n ? -a : a; while (b) [a, b] = [b, a % b]; return a; };
export function chain(p, q, count) { // [[top, bottom], ...] in lowest terms, n = 0..count
  const P = 2n * BigInt(p), Q = BigInt(q), out = [[2n, 1n]]; let a = 2n, b = P, d = Q;
  for (let n = 1; n <= count; n++) { const g = gcd(b, d); out.push([b / g, d / g]); [a, b] = [b, P * b - Q * Q * a]; d *= Q; }
  return out;
}
export const home = (C) => { for (let n = 1; n < C.length; n++) if (C[n][0] === 2n && C[n][1] === 1n) return n; return 0; };
const LIMIT = 260, minus = (x) => String(x).replace("-", "−");
function start(s) { s.p = Math.max(-s.q, Math.min(s.q, s.p)); s.steps = still() ? 24 : 0; s.C = chain(s.p, s.q, LIMIT); s.home = home(s.C.slice(0, 13)); s.theta = Math.acos(s.p / s.q); }
const pick = (p, q) => (s) => { s.set("q", q); s.set("p", p); start(s); };

export default {
  live: true,
  controls: [
    { type: "button", label: "1/3", act: pick(1, 3) }, { type: "button", label: "1/2", act: pick(1, 2) }, { type: "button", label: "3/5", act: pick(3, 5) }, { type: "button", label: "7/8", act: pick(7, 8) },
    { id: "p", label: "Top of the fraction", min: -12, max: 12, step: 1, value: 1, act: (s) => { if (Math.abs(s.p) > s.q) s.set("q", Math.abs(s.p)); start(s); } },
    { id: "q", label: "Bottom of the fraction", min: 1, max: 12, step: 1, value: 3, act: (s) => { if (Math.abs(s.p) > s.q) s.set("p", Math.sign(s.p) * s.q); start(s); } },
  ],
  init: start,
  draw(g, s) {
    const { w, h } = g, wide = w > 540, r = wide ? Math.min(w * 0.3, h * 0.43) : Math.min(w * 0.42, h * 0.255), cx = wide ? w * 0.33 : w / 2, cy = wide ? h / 2 : r + 26;
    if (!still() && s.steps < LIMIT - 1) s.steps += g.dt * (s.steps < 8 ? 1.7 : Math.min(26, 1.7 + (s.steps - 8) * 0.55)); if (s.home && s.steps > LIMIT - 2) s.steps = s.home * 2;
    const n = Math.floor(s.steps), e = walk(g, cx, cy, r, -s.theta, s.steps, { width: s.home ? 2.5 : n > 60 ? 1 : 1.5, alpha: s.home ? 0.95 : n > 60 ? 0.5 : 0.8, start: 0 });
    const c = s.p / s.q, tip = [cx + r * Math.cos(-s.theta), cy + r * Math.sin(-s.theta)]; // the chosen cosine, on the level line
    g.line([[cx - r, cy], [cx + r, cy]], g.faint, 1); g.dash(tip, [cx + r * c, cy], g.dim); g.line([[cx, cy], [cx + r * c, cy]], g.ink, 3); if (n < 12 || s.home) label(g, s.p ? `${minus(s.p)}/${s.q}` : "0", cx + (r * c) / 2, cy + 20, { size: 15, align: "center", color: g.ink });
    if (!s.home) for (let k = 1; k <= n; k++) g.dot(cx + r * Math.cos(k * s.theta), cy - r * Math.sin(k * s.theta), 2, g.phase((-k * s.theta) / (2 * Math.PI)));
    g.ring(cx + r, cy, 8, g.ink, 2); g.glow(e[0], e[1], 24, (-n * s.theta) / (2 * Math.PI), 1); g.dot(e[0], e[1], 3.5, g.ink);
    label(g, "home", cx + r - 14, cy - 12, { size: 13, align: "right", color: g.ink });
    // The exact ledger.
    const x = wide ? w * 0.69 : 18, y = wide ? h * 0.14 : cy + r + 40, room = wide ? 9 : Math.max(3, Math.floor((h - y - 34) / 23)), gap = wide ? Math.min(38, (h * 0.74) / 10) : 23, from = Math.min(room, Math.max(1, n));
    g.text("step", x, y - 4, { size: 13 }); g.text("2 × cosine, exactly", x + 48, y - 4, { size: 13 });
    for (let k = 1; k <= from; k++) { const [a, b] = s.C[k], done = a === 2n && b === 1n; g.text(String(k), x, y + k * gap - 6, { size: 14, mono: true }); g.text(b === 1n ? minus(a) : `${minus(a)}/${b}`, x + 48, y + k * gap - 6, { size: wide ? 17 : 15, mono: true, color: done ? g.phase(0) : g.ink }); if (done) { g.text("home", x + 48 + 30, y + k * gap - 6, { size: 14, color: g.ink }); if (s.home === k) break; } }
    const last = y + (room + 1) * gap - 6;
    if (!s.home && n > room) { const base = `bottom is ${Number(s.C[1][1])}`; g.text(`${n}`, x, last, { size: 14, mono: true }); g.text(base, x + 48, last, { size: 15, color: g.ink }); g.text(n, x + 49 + g.ctx.measureText(base).width, last - 6, { size: 13, color: g.ink }); }
    if (s.home > room && n >= s.home) { g.text(s.home, x, last, { size: 14, mono: true }); g.text("2", x + 48, last, { size: 15, mono: true, color: g.phase(0) }); g.text("home", x + 78, last, { size: 14, color: g.ink }); }
  },
  read: (s) => [["Angle per step", `${((s.theta * 180) / Math.PI).toFixed(4)}°`], ["Steps taken", Math.floor(s.steps)], ["Comes home", s.home ? `after ${s.home}` : "never", s.home ? "still" : "moves"]],
  say: (s) => s.home ? `A rare case. The steps land exactly on home after ${s.home} ${s.home === 1 ? "step" : "steps"}, and then repeat for ever.` : `The dot will never land on home, however long it walks. Home would need the number on the ledger to be exactly 2, but its bottom only grows: ${s.C[1][1]}, ${s.C[2][1]}, ${s.C[3][1]} and on.`,
};
