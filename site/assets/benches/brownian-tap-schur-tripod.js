// Random walkers B(t) seen at three times, and a resistor chain tapped at the same places. The walkers' covariance
// (measured from the paths drawn) settles to min(u, v); the chain's response matrix is exactly its inverse.
import { gauss, invert } from "./_g2.js";
const T = 5, STEPS = 150, MAX = 3000, HUES = [0.02, 0.3, 0.75];
export const clock = (u) => u.map((a) => u.map((b) => Math.min(a, b)));
// The chain with everything but the taps eliminated: series resistances between neighbouring taps, first one grounded.
export function chain(u) { const c = u.map((x, i) => 1 / (x - (u[i - 1] ?? 0))); return u.map((_, i) => u.map((_, j) => (i === j ? c[i] + (c[i + 1] ?? 0) : Math.abs(i - j) === 1 ? -c[Math.max(i, j)] : 0))); }
export function walk(rnd = Math.random) { const p = new Float32Array(STEPS + 1), d = Math.sqrt(T / STEPS); for (let i = 1; i <= STEPS; i++) p[i] = p[i - 1] + d * gauss(rnd); return p; }
export const covariance = (paths, u) => { const k = u.map((x) => Math.round((x / T) * STEPS)); return k.map((a) => k.map((b) => paths.reduce((q, p) => q + p[a] * p[b], 0) / Math.max(1, paths.length))); };
const taps = (v) => (s) => { s.u = v; s.stale = true; }, clear = (s) => { s.paths = []; s.ghost = null; s.cov = null; };

export default {
  live: true,
  controls: [{ type: "button", label: "Taps at 1, 2 and 4", act: taps([1, 2, 4]) }, { type: "button", label: "Three close taps", act: taps([2.4, 2.7, 3]) }, { type: "button", label: "Spread wide", act: taps([0.5, 2.5, 4.8]) }, { type: "button", label: "Start new walkers", act: clear }],
  init(s) { clear(s); s.u = [1, 2, 4]; s.pick = -1; for (let i = 0; i < 260; i++) s.paths.push(walk()); }, resize(s) { s.ghost = null; },
  down(s, g) { if (!s.f) return; s.pick = s.u.reduce((b, u, i) => (Math.abs(s.f.X(u) - s.pointer.x) < Math.abs(s.f.X(s.u[b]) - s.pointer.x) ? i : b), 0); this.drag(s, g); },
  drag(s, g) { const i = s.pick, u = [...s.u]; if (i < 0) return; u[i] = g.clamp(Math.round(s.f.invX(s.pointer.x) * 10) / 10, (u[i - 1] ?? 0) + 0.2, (u[i + 1] ?? T + 0.1) - 0.1 - (i < 2 ? 0.1 : 0)); s.u = u; s.stale = true; },
  up(s) { s.pick = -1; },
  draw(g, s) {
    const { w, h, ctx } = g, wide = w > 560, m = wide ? 34 : 22, f = (s.f = g.frame(m, 10, w - 2 * m, Math.max(60, Math.min(h * (wide ? 0.5 : 0.44), h - 212)), [0, T], [-5.4, 5.4])), cy = f.y + f.h + 34, trace = (c, p, d) => { c.beginPath(); for (let i = 0; i <= STEPS; i++) c.lineTo(f.X((i * T) / STEPS) * d, f.Y(p[i]) * d); c.stroke(); };
    const add = []; for (let i = 0; i < 6 && s.paths.length < MAX; i++) { add.push(walk()); s.paths.push(add.at(-1)); }
    if (!s.ghost || s.ghost.w !== w) { s.ghost = new OffscreenCanvas(Math.ceil(w * 2), Math.ceil((f.y + f.h) * 2)); s.ghost.w = w; add.splice(0, 9, ...s.paths.slice(-700)); }
    const q = s.ghost.getContext("2d"); q.globalCompositeOperation = "lighter"; q.strokeStyle = g.phase(0.02, 0.055); q.lineWidth = 1.4; add.forEach((p) => s.paths.length < 1000 && trace(q, p, 2)); ctx.drawImage(s.ghost, 0, 0, w, f.y + f.h);
    ctx.lineWidth = 1.2; for (let k = 0; k < 5; k++) { const n = s.paths.length, p = s.paths[(Math.floor(g.t * 1.2) * 5 + k) % n], u = (g.t * 1.2) % 1, e = Math.floor(Math.min(1, u * 1.6) * STEPS); ctx.strokeStyle = `rgba(243,236,223,${0.75 * Math.min(1, (1 - u) * 3)})`; ctx.beginPath(); for (let i = 0; i <= e; i++) ctx.lineTo(f.X((i * T) / STEPS), f.Y(p[i])); ctx.stroke(); g.dot(f.X((e * T) / STEPS), f.Y(p[e]), 2.4 * Math.min(1, (1 - u) * 3), g.ink); }
    if (!s.cov || s.stale || add.length) { s.cov = covariance(s.paths, s.u); s.stale = false; }
    const X0 = f.X(0), X1 = f.X(T), n = 40, zig = [[X0, cy]]; for (let i = 0; i < n; i++) zig.push([g.lerp(X0, X1, (i + 0.5) / n), cy + (i % 2 ? 7 : -7)]); zig.push([X1, cy]); g.line(zig, g.dim, 1.6);
    g.line([[X0, cy], [X0, cy + 14]], g.dim, 1.6); [9, 6, 3].forEach((r, i) => g.line([[X0 - r, cy + 14 + i * 4], [X0 + r, cy + 14 + i * 4]], g.dim, 1.6));
    s.u.forEach((u, i) => { const x = f.X(u), hue = HUES[i]; g.line([[x, f.y], [x, cy]], g.phase(hue, 0.8), i === s.pick ? 3 : 1.6); g.glow(x, cy, 20, hue, 1); g.dot(x, cy, 5, g.ink); g.text(u.toFixed(1), x, cy + 26, { align: "center", color: g.phase(hue), size: 15 }); });
    g.text("time, and resistance from the ground", wide ? w / 2 : X1, cy + 46, { size: 13, align: wide ? "center" : "right" });
    const top = cy + 84, tall = (h - top - 6) / 3, size = w * (wide ? 0.09 : 0.135), D = invert(chain(s.u));
    [[s.cov, "Walkers, measured", w * 0.27], [D, "Resistors, computed", w * 0.74]].forEach(([M, name, cx]) => { g.text(name, cx, top - 10, { align: "center", color: g.ink, size: wide ? 15 : 14 });
      M.forEach((r, i) => r.forEach((v, j) => { const x = cx + (j - 1.5) * size, y = top + i * tall, k = g.clamp(v / 5); ctx.fillStyle = g.phase(HUES[Math.min(i, j)], 0.1 + 0.5 * k); ctx.fillRect(x + 1, y + 1, size - 2, tall - 2); g.text(v.toFixed(2), x + size / 2, y + tall / 2, { align: "center", base: "middle", color: g.ink, size: g.clamp(tall * 0.36, 13, 16) }); })); });
  },
  read: (s) => { const c = clock(s.u), d = s.cov ? Math.max(...s.cov.flatMap((r, i) => r.map((v, j) => Math.abs(v - c[i][j])))) : 0; return [["Walkers so far", s.paths.length], ["Largest gap between tables", d.toFixed(2)], ["Resistance between last two taps", (s.u[2] - s.u[1]).toFixed(1)]]; },
  say: (s) => s.paths.length < 200 ? "Only a few walkers so far, so their table is still jumpy. Watch it settle towards the resistors' table." : `Hundreds of jittering walkers and one chain of resistors give the same table. Each entry is simply the smaller of two readings, such as ${s.u[0].toFixed(1)} for taps at ${s.u[0].toFixed(1)} and ${s.u[2].toFixed(1)}. Drag a tap.`,
};
