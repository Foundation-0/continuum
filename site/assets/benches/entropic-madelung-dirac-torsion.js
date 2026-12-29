// Two spinning streams cross at the inner horizon of a round charged hole (Einstein's gravity, charge² = 0.9, M = 1).
// Torsion adds a push between them, strength λ. The crossing-light equations are integrated live for the chosen λ.
import { inflate, at, words, rng } from "./_g6.js";
const START = 12, END = 40, sim = (lam) => inflate({ lam, end: END, dx: 0.2, dv: 0.1 });
export const run = sim;
// Growth rate of the mass, d ln M / dv, over the last stretch.
export const rate = (rows) => { const b = rows[rows.length - 1], a = at(rows, b.v - 7, "mv"); return Math.log(b.mv / a) / 7; };
const GHOSTS = [-1000, 0, 1000];
export default {
  live: true,
  controls: [
    { id: "lam", label: "Spin push between the streams", min: -1000, max: 1000, step: 50, value: 600, fmt: (v) => (v === 0 ? "off" : v > 0 ? `+${v}` : String(v)) },
    { type: "button", label: "Push hard", act: (s) => s.set("lam", 1000) }, { type: "button", label: "Switch it off", act: (s) => s.set("lam", 0) }, { type: "button", label: "Pull hard", act: (s) => s.set("lam", -1000) },
  ],
  init(s) { s.clock = 4; s.memo = {}; const r = rng(5); s.dots = Array.from({ length: 220 }, (_, i) => ({ side: i % 2, u: (i * 0.618) % 1, off: (r() * 2 - 1) * 1.05 })); },
  draw(g, s) {
    const need = [s.lam, ...GHOSTS].find((l) => !s.memo[l]); if (need !== undefined) { s.memo[need] = sim(need); s.redraw(); } const R = s.memo[s.lam] || s.memo[s.last]; s.last = s.memo[s.lam] ? s.lam : s.last;
    s.clock += g.dt; const { w, h } = g, side = w > 560, v = START + (END - START) * g.clamp((s.clock % 9) / 7), m = (s.m = at(R.rows, v, "m")), push = (s.push = at(R.rows, v, "push")); s.end = R.rows[R.rows.length - 1]; s.rate = rate(R.rows);
    const bw = side ? w * 0.46 : w, bh = side ? h : h * 0.46, cx = bw / 2, cy = bh * (side ? 0.48 : 0.5), L = Math.min(bw * 0.45, bh * (side ? 0.42 : 0.36)), force = Math.sign(push) * g.clamp(Math.log10(1 + Math.abs(push)) / 7.6), heat = g.clamp(Math.log10(m + 1) / 4);
    // The crossing: infalling light comes down from the right, leaking light from the left; a push swells the crossing sideways, a pull pinches it.
    g.glow(cx, cy, L * (0.5 + 1.1 * heat), 0.25, 0.25 + 0.7 * heat);
    const path = (q, u, o) => { const t = u * 2 - 1, wide = (side ? 22 : 15) * (1 + (force > 0 ? 2.4 : 0.93) * force * Math.exp(-t * t * 5)); return [cx + L * (q ? t : -t) * 0.98 + o * wide, cy + L * t * 0.98 + (q ? -1 : 1) * o * wide]; };
    for (const q of [0, 1]) for (const o of [-1.15, 1.15]) g.line(Array.from({ length: 41 }, (_, i) => path(q, i / 40, o)), "rgba(200,190,215,.4)", 1.2);
    for (const d of s.dots) { const u = (d.u + g.t * 0.16) % 1, [x, y] = path(d.side, u, d.off), a = g.t * (d.side ? 5 : -5) + d.u * 40, e = Math.sin(u * Math.PI); g.glow(x, y, 10, d.side ? 0.02 : 0.62, e); g.line([[x - 5 * Math.cos(a), y - 5 * Math.sin(a) * 0.5], [x + 5 * Math.cos(a), y + 5 * Math.sin(a) * 0.5]], `rgba(243,236,223,${0.9 * e})`, 1.6); }
    g.ring(cx, cy, 7 + 24 * heat, g.ink, 1.5); if (side) g.text("Two spinning streams meet at the inner horizon", 14, 24, { size: 13 });
    // Push gauge, a signed log scale.
    const gy = bh - 24, gw = Math.min(200, bw * 0.6); g.line([[cx - gw / 2, gy], [cx + gw / 2, gy]], g.dim, 1.5); g.line([[cx, gy - 5], [cx, gy + 5]], g.dim, 1.5); g.dot(cx + force * gw / 2, gy, 5.5); g.text("pull", cx - gw / 2 - 8, gy + 5, { size: 13, align: "right" }); g.text("push", cx + gw / 2 + 8, gy + 5, { size: 13 });
    const f = side ? g.frame(w * 0.54, 50, w * 0.42, h - 100, [START, END], [-0.3, 4]) : g.frame(34, bh + 34, w - 52, h - bh - 66, [START, END], [-0.3, 4]);
    g.text("Mass at the inner horizon", f.x, f.y - 16, { size: 14, color: g.ink }); for (const e of [0, 2, 4]) { g.dash([f.x, f.Y(e)], [f.x + f.w, f.Y(e)], g.faint); g.text(["1", "", "100", "", "10,000"][e], f.x + f.w, f.Y(e) - 6, { size: 13, align: "right", color: g.dim }); }
    const curve = (rows, end) => rows.filter((r) => r.v <= end).map((r) => [f.X(r.v), f.Y(Math.log10(r.m))]);
    for (const l of GHOSTS) if (s.memo[l]) g.line(curve(s.memo[l].rows, END), "rgba(200,190,215,.3)", 5); g.line(curve(R.rows, v), g.ink, 2.8); g.glow(f.X(v), f.Y(Math.log10(m)), 26, 0.25, 1); g.text("time", f.x + f.w, f.y + f.h + 18, { size: 13, align: "right" });
  },
  read: (s) => [["Mass at the end", words(s.end.m)], ["Spin pressure at the end", s.lam ? `${s.push < 0 ? "−" : "+"}${words(Math.abs(s.end.push))}` : "none", s.lam ? "moves" : "still"], ["Growth per unit of time", s.rate.toFixed(4)]],
  say: (s) => s.lam === 0 ? "With no spin push the mass runs away. The pale band holds the strongest push and the strongest pull tried: you can hardly tell them apart." : `The spins ${s.lam > 0 ? "shove the streams apart sideways" : "squeeze the streams together"} with a pressure that reaches ${words(Math.abs(s.end.push))}, and still the mass climbs at the same pace. The rescue fails.`,
};
