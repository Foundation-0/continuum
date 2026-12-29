// The same arrow, turned 53.13° per step by R = (1/5)[[3,−4],[4,3]]. On the left it is only turned.
// On the right, half of it (the second coordinate) is thrown away after every turn. Height is time.
import { again, ease, TAU } from "./_g1.js";
export const turn = ([x, y]) => [(3 * x - 4 * y) / 5, (4 * x + 3 * y) / 5], back = ([x, y]) => [(3 * x + 4 * y) / 5, (3 * y - 4 * x) / 5];
export function run(start, steps, halve) { let v = start; const out = [v]; for (let t = 0; t < steps; t++) { v = turn(v); if (halve) v = [v[0], 0]; out.push(v); } return out; }
export const energy = ([x, y]) => x * x + y * y;
export const rewind = (v, steps) => { for (let t = 0; t < steps; t++) v = back(v); return v; };
const MAX = 12, TH = Math.atan2(4, 3), pct = (e) => (e > 0.9999999 ? "100%" : e < 1e-20 ? "0%" : `${+(100 * e).toPrecision(2)}%`.replace(/(\d\.?\d*)e-(\d+)%/, (_, a, b) => (100 * e).toFixed(+b + 1) + "%"));
const first = (s) => (s.deg === UNLUCKY ? [0.8, 0.6] : [Math.cos((s.deg * Math.PI) / 180), Math.sin((s.deg * Math.PI) / 180)]), UNLUCKY = 37;

export default {
  controls: [
    { id: "n", label: "Turns", min: 0, max: MAX, step: 1, value: MAX, act: (s) => s.set("undo", false) },
    { id: "deg", label: "Starting direction", min: 0, max: 180, step: 1, value: 0, fmt: (v) => `${v === UNLUCKY ? "36.87" : v}°` },
    { id: "undo", type: "toggle", label: "Rewind", value: false }, { type: "button", label: "An unlucky start", act: (s) => { s.set("undo", false); s.set("deg", UNLUCKY); s.show = 0; } }, { type: "button", label: "Play from the start", act: (s) => { s.set("undo", false); s.set("n", MAX); s.show = 0; } },
  ],
  init(s) { s.show = MAX; s.rew = 0; s.yaw = 0.5; s.pitch = 0.42; },
  draw(g, s) {
    const { w, h } = g, v0 = first(s), step = g.dt * 3.2, near = (a, b, d) => (Math.abs(b - a) <= d ? b : a + Math.sign(b - a) * d); s.show = near(s.show, s.n, step); s.rew = near(s.rew, s.undo ? s.n : 0, s.undo ? step : 1); if (s.show !== s.n || s.rew !== (s.undo ? s.n : 0)) again(s);
    const R = Math.min(w * 0.2, h * 0.24, 130), lid = R * Math.sin(s.pitch), floor = h - 62 - lid, rise = (floor - 20 - lid) / MAX;
    s.end = [false, true].map((halve, side) => {
      const cx = w * (side ? 0.75 : 0.25), P0 = g.view3(cx, floor, R, s.yaw, s.pitch, 400), P = (x, y, t) => P0([x, (t * rise) / R / Math.cos(s.pitch), y]), path = run(v0, MAX, halve), now = s.show, F = Math.floor(now);
      // where the arrow is at a fractional time: turn for most of the step, then drop the hidden half
      const at = (t) => { const k = Math.min(MAX - 1, Math.floor(t)), u = t - k, v = path[k], a = Math.min(1, u / (halve ? 0.72 : 1)) * TH, c = Math.cos(a), q = Math.sin(a), x = v[0] * c - v[1] * q, y = v[0] * q + v[1] * c; return halve && u > 0.72 ? [x, y * (1 - (u - 0.72) / 0.28)] : [x, y]; };
      for (let t = 0; t <= MAX; t += halve ? 1 : 2) { const c = []; for (let a = 0; a <= 40; a++) c.push(P(Math.cos((a * TAU) / 40), Math.sin((a * TAU) / 40), t)); if (t === 0 || t === MAX || !halve) g.line(c, t === 0 ? "rgba(243,236,223,.35)" : "rgba(200,190,215,.1)", 1); if (halve) g.line([P(-1, 0, t), P(1, 0, t)], "rgba(200,190,215,.16)", 1); }
      g.dash(P(0, 0, 0), P(0, 0, MAX), g.faint, 1);
      const D = 0.08; for (let t = 0; t < now - 1e-9; t += D) { const e = Math.min(now, t + D), a = at(t), b = at(e), A = P(...a, t), B = P(...b, e), hue = (Math.atan2(a[1], a[0]) + TAU) / TAU, r = Math.hypot(...a); if (r < 1e-9) continue; g.fill([P(0, 0, t), A, B, P(0, 0, e)], g.phase(hue, 0.1 + 0.42 * r)); g.line([A, B], g.phase(hue, 0.35 + 0.65 * r), 2.6); }
      const here = at(now), H = P(...here, now), O = P(0, 0, now), hue = (Math.atan2(here[1], here[0]) + TAU) / TAU, r = Math.hypot(...here); const start = P(...v0, 0); g.ring(start[0], start[1], 8, g.ink, 1.5);
      if (s.rew > 0) { // undo the turns: same length, turned back
        const a0 = Math.atan2(here[1], here[0]), pts = []; for (let t = 0; t <= s.rew + 1e-9; t += 0.1) pts.push(P(r * Math.cos(a0 - t * TH), r * Math.sin(a0 - t * TH), now - t)); if (pts.length) g.line(pts, g.ink, 2);
        const e = [r * Math.cos(a0 - s.rew * TH), r * Math.sin(a0 - s.rew * TH)], E = P(...e, now - s.rew), Q = P(0, 0, now - s.rew); g.arrow(...Q.slice(0, 2), ...E.slice(0, 2), g.ink, 3, 11); g.glow(E[0], E[1], 14 + 22 * r, (a0 - s.rew * TH) / TAU, 0.3 + 0.7 * r);
      } else { g.arrow(O[0], O[1], H[0], H[1], g.ink, 3, 11); g.glow(H[0], H[1], 12 + 26 * r, hue, r); }
      g.text(side ? "Half thrown away" : "Only turned", cx, h - 34, { size: 15, align: "center", color: g.ink }); g.text(`${pct(energy(here))} left`, cx, h - 13, { size: 15, align: "center", mono: true, color: g.ink }); return energy(path[s.n]);
    });
  },
  drag(s, g, dx, dy) { s.yaw += dx * 0.01; s.pitch = g.clamp(s.pitch + dy * 0.006, 0.12, 0.9); },
  read: (s) => [["Energy, only turned", pct(s.end[0]), "still"], ["Energy, half thrown away", pct(s.end[1]), "wrong"], ["Ratio", s.end[1] < 1e-20 ? "no limit" : Math.round(s.end[0] / s.end[1]).toLocaleString("en-US")]],
  say(s) { if (s.undo) return s.end[1] < 1e-20 ? "Turned back, the left arrow lands in its ring. On the right there is nothing left to turn." : "Both are turned back by the same steps. The left arrow lands exactly in its starting ring. The right one cannot: what was thrown away does not come back."; if (s.n === 0) return "Two identical arrows, before anything happens."; if (s.end[1] < 1e-20) return "This start turns straight into the part that gets thrown away, so the right side goes dark after one step."; return `After ${s.n} turn${s.n === 1 ? "" : "s"} the left arrow is untouched. The right one lost its hidden half each time, and ${pct(s.end[1])} of its energy is left. Try to rewind.`; },
};
