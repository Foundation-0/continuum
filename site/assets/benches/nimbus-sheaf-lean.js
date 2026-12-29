// An arrow carried round a loop, turned on each edge by the angle with cosine (1−t²)/(1+t²) and
// sine 2t/(1+t²). The leftover turn H satisfies ‖H − I‖² = 4(1 − cos of the total). Colour is heading.
import { ease, halo, TAU } from "./_g1.js";
export const edgeTurn = (t) => 2 * Math.atan(t);
export function loop(ts) { let c = 1, s = 0; for (const t of ts) { const q = 1 + t * t, a = (1 - t * t) / q, b = (2 * t) / q; [c, s] = [c * a - s * b, s * a + c * b]; } return { cos: c, sin: s, gap: (c - 1) ** 2 * 2 + 2 * s * s }; }
const deg = (a) => ((a * 180) / Math.PI), wrap = (a) => a - TAU * Math.round(a / TAU), show = (a) => { const d = deg(wrap(a)); return `${Math.abs(d) < 0.05 ? 0 : +d.toFixed(1)}°`.replace("-", "−"); };
const preset = (ts, t) => (s) => { s.ts = ts; s.n = ts.length; s.set("t", t); s.u = 0; s.goal = [0, 0, 0, 0]; s.kind = ts.some((x) => x !== ts[0]) ? "mixed" : "even"; };

export default {
  live: true, touch: "pan-y",
  controls: [
    { type: "button", label: "Triangle, 3-4-5 turns", act: preset([0.5, 0.5, 0.5], 0.5) }, { type: "button", label: "Square that closes", act: preset([1, 1, 1, 1], 1) }, { type: "button", label: "Home upside down", act: preset([1, 1, 0, 0], 1) },
    { id: "t", label: "Turn on every edge", min: 0, max: 1.75, step: 0.01, value: 0.5, fmt: (v) => `${deg(edgeTurn(v)).toFixed(1)}°`, act: (s) => { s.ts = s.ts.map(() => s.t); s.kind = "even"; } },
    { type: "button", label: "Spin the compasses", act: (s) => { s.goal = s.goal.map((a, i) => a + [1.9, -1.3, 2.6, -2.2][i]); } },
  ],
  init(s) { s.ts = [0.5, 0.5, 0.5]; s.n = 3; s.kind = "even"; s.u = 1.9; s.goal = [0, 0, 0, 0]; s.comp = [0, 0, 0, 0]; },
  draw(g, s) {
    const { w, h } = g, n = s.n, R = Math.min(w * 0.35, h * (n === 3 ? 0.39 : 0.33)), cx = w / 2, cy = h / 2 + (n === 3 ? R * 0.32 : 0), len = R * 0.42, a0 = n === 3 ? -Math.PI / 2 : -Math.PI * 0.75;
    const V = (s.V = Array.from({ length: n }, (_, i) => [cx + R * Math.cos(a0 + (i * TAU) / n), cy + R * Math.sin(a0 + (i * TAU) / n)])), th = s.ts.map(edgeTurn), lap = th.reduce((a, b) => a + b, 0); s.u += g.dt / 7;
    const head = (u) => { const L = Math.floor(u), x = (u - L) * n, k = Math.min(n - 1, Math.floor(x)); let a = 0.5 * Math.PI + L * lap; for (let i = 0; i < k; i++) a += th[i]; return a + th[k] * (x - k); };
    const place = (u) => { const x = (u - Math.floor(u)) * n, k = Math.min(n - 1, Math.floor(x)), p = V[k], q = V[(k + 1) % n], f = x - k; return [p[0] + (q[0] - p[0]) * f, p[1] + (q[1] - p[1]) * f]; };
    const tip = (u) => { const [x, y] = place(u), a = head(u); return [x + len * Math.cos(a), y - len * Math.sin(a)]; };
    // the trail of the last two laps: a ribbon from the path to the arrow's tip
    const M = 280, from = Math.max(0, s.u - 2); for (let i = 0; i < M; i++) { const a = from + ((s.u - from) * i) / M, b = from + ((s.u - from) * (i + 1)) / M, k = (i + 1) / M, hue = head((a + b) / 2) / TAU; g.fill([place(a), tip(a), tip(b), place(b)], g.phase(hue, 0.05 + 0.3 * k * k)); g.line([tip(a), tip(b)], g.phase(hue, 0.3 + 0.7 * k), 2.4); if (i % 6 === 0) g.line([place(a), tip(a)], g.phase(hue, 0.25 + 0.45 * k), 1); }
    g.line(V, "rgba(243,236,223,.75)", 1.6, true);
    // home: the arrow that left, the arrow that came back, and the gap between them
    const laps = Math.floor(s.u + 1e-9), H = V[0], out = 0.5 * Math.PI + (laps - 1) * lap, L = len * 1.25, end = (a, r) => [H[0] + r * Math.cos(a), H[1] - r * Math.sin(a)];
    if (laps >= 1) { const d = wrap(lap); g.dash(H, end(out, L), g.ink, 2); g.arrow(...H, ...end(out + lap, L), g.ink, 2.6, 11); if (Math.abs(d) > 0.02) { const arc = []; for (let i = 0; i <= 40; i++) arc.push(end(out + (d * i) / 40, L * 0.62)); g.line(arc, g.ink, 2); } }
    // stations, their compasses, and each edge's rule as written in those compasses
    s.comp = s.comp.map((v, i) => ease(v, s.goal[i], g.dt, 5));
    V.forEach(([x, y], i) => { const a = s.comp[i] + Math.PI / 2; g.dot(x, y, 11, g.ground); g.ring(x, y, 11, g.ink, 1.6); g.line([[x, y], [x + 10 * Math.cos(a), y - 10 * Math.sin(a)]], g.ink, 2.4);
      const j = (i + 1) % n, [p, q] = V[j], mx = (x + p) / 2, my = (y + q) / 2, dx = mx - cx, dy = my - cy, m = Math.hypot(dx, dy), t = th[i] + s.comp[i] - s.comp[j]; const lx = g.clamp(mx + (dx / m) * 30, 34, w - 34), ly = my + (dy / m) * 26 + 5; halo(g, show(t), lx, ly, { size: 15, mono: true, color: g.ink, align: "center" }); });
    const away = laps ? out + wrap(lap) / 2 + Math.PI : 0; halo(g, "home", H[0] + 36 * Math.cos(away), H[1] - 26 * Math.sin(away) + 5, { size: 14, color: g.ink, align: "center" });
    const p = place(s.u), q = tip(s.u), hue = head(s.u) / TAU; g.glow(q[0], q[1], 34, hue, 1); g.arrow(p[0], p[1], q[0], q[1], g.ink, 4, 14); g.dot(p[0], p[1], 5, g.ink); s.lap = lap; s.H = loop(s.ts);
  },
  down(s) { s.hold = (s.V || []).findIndex(([x, y]) => Math.hypot(x - s.pointer.x, y - s.pointer.y) < 34); },
  drag(s, g, dx, dy) { if (!(s.hold >= 0)) return; const [x, y] = s.V[s.hold], X = s.pointer.x - x, Y = s.pointer.y - y; if (Math.hypot(X, Y) > 6) { const a = Math.atan2(-Y, X) - Math.PI / 2; s.goal[s.hold] = s.comp[s.hold] + wrap(a - s.comp[s.hold]); s.comp[s.hold] = s.goal[s.hold]; } },
  read: (s) => [["Left over after one loop", `${Math.abs(deg(wrap(s.lap))) < 0.005 ? "0" : Math.abs(deg(wrap(s.lap))).toFixed(2)}°`, s.H.gap < 1e-9 ? "still" : "moves"], ["Gap between leaving and returning", s.H.gap < 1e-9 ? "0" : s.H.gap.toFixed(3)], ["Arrows that fit every rule", s.H.gap < 1e-9 ? "any arrow" : "only length zero"]],
  say: (s) => s.H.gap < 1e-9 ? "Nothing is left over. The arrow comes home exactly as it left, every colour stays in its place, and any arrow satisfies all the rules at once." : s.comp.some((v) => Math.abs(Math.sin(v / 2)) > 0.03) ? "You turned the local compasses, so the numbers on the edges changed. The leftover turn did not. It belongs to the loop, not to the labels." : s.kind === "mixed" ? "Two edges turn the arrow a quarter each, two do nothing. It obeys every rule and comes home upside down." : `Every edge turns the arrow by ${deg(edgeTurn(s.t)).toFixed(1)}°, and every step obeys the rule. Yet it comes home pointing ${Math.abs(deg(wrap(s.lap))).toFixed(1)}° away from where it started.`,
};
