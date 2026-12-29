// A loop of eight numbers, rounded down to a grid of marks: q = step·floor(x/step).
// Energy at period 8/k is |Σ x_n e^(−2πikn/8)|², unnormalised. Rounding can create periods 4 and 2.
import { still } from "./_g5.js";
export const NOTE = [3, 1, 1, 0, -3, -1, -1, 0];
export const roundDown = (x, step) => x.map((v) => step * Math.floor(v / step + 1e-9));
export const wave = (x, k) => x.reduce(([a, b], v, n) => [a + v * Math.cos((Math.PI * k * n) / 4), b - v * Math.sin((Math.PI * k * n) / 4)], [0, 0]);
export const energy = (x, k) => { const [a, b] = wave(x, k); return a * a + b * b; };

const LANES = [[1, "Period 8"], [3, "Period 8/3"], [2, "Period 4"], [4, "Period 2"]], HUE = { 1: 0.55, 3: 0.62, 2: 0.25, 4: 0.02 }, LIM = 4.5;
const work = (s) => { s.q = roundDown(s.x, s.step); };
const area = (g) => ({ x: 16, y: 26, w: g.w - 32, h: g.h * 0.47 - 26 }), Y = (a, v) => a.y + a.h / 2 - (v / LIM) * (a.h / 2);
// One quiet oscillator per rhythm. The volume fades by itself unless draw() keeps asking for it.
const sing = (s) => { if (!s.sound) { s.gains?.forEach((n) => n.gain.setTargetAtTime(0, s.ac.currentTime, 0.05)); return; }
  if (!s.ac) { s.ac = new AudioContext(); s.gains = []; for (const [k] of LANES) { const o = s.ac.createOscillator(), n = (s.gains[k] = s.ac.createGain()); o.frequency.value = 165 * k; n.gain.value = 0; o.connect(n).connect(s.ac.destination); o.start(); } } s.ac.resume?.();
  for (const [k] of LANES) { const p = s.gains[k].gain, t = s.ac.currentTime; p.cancelScheduledValues(t); p.setTargetAtTime(0.012 * Math.sqrt(s.E?.[k] || 0), t, 0.04); p.setTargetAtTime(0, t + 0.4, 0.08); } };
const grab = (s, g) => { const a = area(g), i = Math.floor(g.clamp((s.pointer.x - a.x) / a.w, 0, 0.999) * 8); if (s.pointer.just || s.grip == null) s.grip = i; s.x[s.grip] = Math.round(g.clamp(((a.y + a.h / 2 - s.pointer.y) / (a.h / 2)) * LIM, -4, 4) * 4) / 4; work(s); };
export default {
  live: true, touch: "none",
  controls: [
    { id: "step", label: "Coarseness of the grid", min: 0.25, max: 3, step: 0.25, value: 2, act: work },
    { type: "button", label: "Fine grid, step 1", act: (s) => { s.set("step", 1); work(s); } }, { type: "button", label: "Coarse grid, step 2", act: (s) => { s.set("step", 2); work(s); } },
    { type: "button", label: "Original loop", act: (s) => { s.x = [...NOTE]; work(s); } }, { id: "sound", type: "toggle", label: "Listen", value: false, act: sing },
  ],
  init(s) { s.x = [...NOTE]; s.amp = {}; work(s); },
  down: grab, drag: grab, up(s) { s.grip = null; },
  draw(g, s) {
    const { w, h, ctx } = g, a = area(g), cw = a.w / 8, beat = (g.t * 1.6) % 8, z = Y(a, 0);
    s.E = {}; s.E0 = {}; for (const [k] of LANES) { s.E[k] = energy(s.q, k); s.E0[k] = energy(s.x, k); } if (s.sound) sing(s);
    for (let v = -Math.floor(LIM / s.step) * s.step; v <= LIM; v += s.step) g.line([[a.x, Y(a, v)], [a.x + a.w, Y(a, v)]], Math.abs(v) < 1e-9 ? "rgba(243,236,223,.4)" : "rgba(200,190,215,.17)", 1);
    g.text("The loop, and the loop after rounding down", a.x, 18, { size: 14, color: g.ink });
    s.x.forEach((v, i) => { const x = a.x + i * cw, q = s.q[i], hot = Math.floor(beat) === i ? 1 : 0, y = Y(a, q), pad = cw * 0.14;
      const G = ctx.createLinearGradient(0, y, 0, z); G.addColorStop(0, `rgba(243,236,223,${0.55 + 0.3 * hot})`); G.addColorStop(1, `rgba(243,236,223,${0.08 + 0.1 * hot})`); g.fill([[x + pad, z], [x + pad, y], [x + cw - pad, y], [x + cw - pad, z]], G);
      if (Math.abs(q - v) > 1e-9) { g.fill([[x + pad, Y(a, v)], [x + cw - pad, Y(a, v)], [x + cw - pad, y], [x + pad, y]], g.phase(0.25, 0.4)); }
      g.line([[x + pad * 0.6, Y(a, v)], [x + cw - pad * 0.6, Y(a, v)]], g.ink, 2.6); });
    // The rhythms inside the rounded loop, each drawn at its true height and phase.
    const top = h * 0.53, lane = (h - top - 8) / 4, lx = w < 480 ? 92 : 110, rx = w < 480 ? 34 : 60;
    LANES.forEach(([k, name], i) => { const y = top + lane * (i + 0.5), [re, im] = wave(s.q, k), A = (Math.hypot(re, im) / 8) * (k === 4 ? 1 : 2), ph = Math.atan2(im, re), ghost = s.E[k] > 1e-9 && s.E0[k] < 1e-9, W = w - lx - rx - 16; s.amp[k] = (s.amp[k] ?? A) + (A - (s.amp[k] ?? A)) * (still() ? 1 : Math.min(1, g.dt * 7));
      g.text(name, 16, y + (ghost ? -1 : 5), { size: 14, color: s.E[k] < 1e-9 ? g.dim : g.ink }); if (ghost) g.text("ghost", 16, y + 15, { size: 13, color: g.phase(HUE[k]) });
      g.text(s.E[k] < 1e-9 ? "0" : s.E[k].toFixed(s.E[k] < 10 ? 1 : 0), w - 14, y + 5, { size: 14, align: "right", color: g.ink, mono: true });
      const amp = Math.min(lane * 0.44, (lane * 0.44 * s.amp[k]) / 2.2), pts = []; for (let j = 0; j <= 240; j++) { const n = (8 * j) / 240; pts.push([lx + (W * j) / 240, y - amp * Math.cos((Math.PI * k * n) / 4 + ph)]); }
      if (s.amp[k] < 0.004) g.line([[lx, y], [lx + W, y]], g.faint, 1); else { ctx.save(); ctx.shadowColor = g.phase(HUE[k]); ctx.shadowBlur = 14; g.line(pts, g.phase(HUE[k]), 2.4); ctx.restore(); }
      if (s.amp[k] > 0.004) g.glow(lx + (W * beat) / 8, y - amp * Math.cos((Math.PI * k * beat) / 4 + ph), 24, HUE[k], 1); });
  },
  read: (s) => [["Energy at period 4", s.E[2] < 1e-9 ? "0" : s.E[2].toFixed(2), s.E[2] < 1e-9 ? "still" : "wrong"], ["Energy at period 2", s.E[4] < 1e-9 ? "0" : s.E[4].toFixed(2), s.E[4] < 1e-9 ? "still" : "wrong"], ["Largest rounding", Math.max(...s.x.map((v, i) => v - s.q[i])).toFixed(2)]],
  say: (s) => { const pure = s.E0[2] < 1e-9 && s.E0[4] < 1e-9, ghost = s.E[2] > 1e-9 || s.E[4] > 1e-9, exact = s.x.every((v, i) => Math.abs(v - s.q[i]) < 1e-9);
    return exact ? (pure ? "Every height sits on a grid line, so rounding changes nothing. The two lower rhythms are silent." : "Every height sits on a grid line, so rounding changes nothing. All the rhythms here belong to your loop.") : pure && ghost ? "The loop never contained the lower rhythms. Rounding down to a coarse grid created them: they are ghosts of the measurement." : pure ? "Rounding moved the heights, yet here it happened to add no new rhythm." : "Your loop already holds these rhythms, and rounding shifts how strong each one looks."; },
};
