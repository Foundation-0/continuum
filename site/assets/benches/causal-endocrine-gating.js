// Two lamps read the same 60-step signal. Quick lamp: on when s ≥ 1/2. Patient lamp: a slow average
// g ← (1−ε)g + ε·s, on at g ≥ 5/8, off at g ≤ 3/8, otherwise it keeps its state.
import { ease, box, halo, rng } from "./_g1.js";
export const T = 60, HI = 5 / 8, LO = 3 / 8;
export const SIGNALS = {
  flicker: () => Array.from({ length: T }, (_, t) => (t % 2 ? 7 / 16 : 9 / 16)),
  spikes: () => Array.from({ length: T }, (_, t) => (t === 6 || t === 17 ? 1 : t === 33 || t === 40 ? 0 : t >= 28 && t < 44 ? 7 / 8 : 1 / 8)),
  step: () => Array.from({ length: T }, (_, t) => (t < 30 ? 1 / 8 : 7 / 8)),
  dusk: () => { const r = rng(5); return Array.from({ length: T }, (_, t) => Math.min(1, Math.max(0, 0.5 + 0.42 * Math.cos((t / 59) * Math.PI) + (r() - 0.5) * 0.5))); },
};
export function lamps(sig, eps) {
  const fast = [], slow = [], avg = []; let g = sig[0], on = g >= HI;
  sig.forEach((s, t) => { if (t) g = (1 - eps) * g + eps * s; if (g >= HI) on = true; else if (g <= LO) on = false; avg.push(g); fast.push(s >= 0.5); slow.push(on); });
  const flips = (a) => a.flatMap((v, t) => (t && v !== a[t - 1] ? [t] : []));
  return { fast, slow, avg, fastFlips: flips(fast), slowFlips: flips(slow) };
}
const times = (n) => (n === 1 ? "once" : n === 2 ? "twice" : `${n} times`);
const load = (k) => (s) => { s.sig = SIGNALS[k](); s.kind = k; s.head = k === "step" ? 24 : 0; }, WARM = 0.02, COOL = 0.55;

export default {
  live: true, touch: "none",
  controls: [
    { type: "button", label: "Dusk", act: load("dusk") }, { type: "button", label: "Pure flicker", act: load("flicker") }, { type: "button", label: "Spikes", act: load("spikes") }, { type: "button", label: "One clean change", act: load("step") },
    { id: "eps", label: "Speed of the slow average", min: 0.025, max: 1.5, step: 0.025, value: 0.125 },
  ],
  init(s) { load("dusk")(s); s.b = [1, 1]; s.head = 22; },
  draw(g, s) {
    const { w, h } = g, L = (s.L = lamps(s.sig, s.eps)); if (!s.pointer.down) s.head = (s.head + g.dt * 5) % T; const now = Math.floor(s.head), lampH = Math.min(h * 0.36, 180), F = (s.F = g.frame(16, lampH + 16, w - 32, h - lampH - 88, [0, T], [-0.06, 1.06]));
    // lamps
    [["Quick lamp", L.fast, L.fastFlips, WARM], ["Patient lamp", L.slow, L.slowFlips, COOL]].forEach(([name, on, flips, hue], i) => {
      const x = w * (i ? 0.73 : 0.27), y = lampH * 0.42, r = Math.min(24, lampH * 0.15); s.b[i] = ease(s.b[i], on[now] ? 1 : 0, g.dt, 9); const n = flips.filter((t) => t <= now).length;
      g.line([[x, 0], [x, y - r - 5]], g.faint, 1.5); g.glow(x, y, Math.min(lampH * 0.75, w * 0.24), hue, s.b[i]); g.dot(x, y, r, g.phase(hue, 0.1 + 0.55 * s.b[i])); g.dot(x, y, r * 0.55, `rgba(243,236,223,${s.b[i]})`); g.ring(x, y, r, s.b[i] > 0.5 ? g.ink : g.dim, 1.5);
      g.text(name, x, lampH - 16, { size: 16, color: g.ink, align: "center" }); g.text(`${n} flip${n === 1 ? "" : "s"} so far`, x, lampH + 3, { size: 14, align: "center" }); });
    // the signal, the gap, the slow average
    const X = (t) => F.X(t + 0.5); g.ctx.save(); g.ctx.beginPath(); g.ctx.rect(F.x, F.y - 4, F.w, F.h + 8); g.ctx.clip();
    g.ctx.fillStyle = g.phase(COOL, 0.13); g.ctx.fillRect(F.x, F.Y(HI), F.w, F.Y(LO) - F.Y(HI)); g.dash([F.x, F.Y(0.5)], [F.x + F.w, F.Y(0.5)], g.phase(WARM, 0.8), 1.2);
    g.line([[F.x, F.Y(HI)], [F.x + F.w, F.Y(HI)]], g.phase(COOL, 0.7), 1); g.line([[F.x, F.Y(LO)], [F.x + F.w, F.Y(LO)]], g.phase(COOL, 0.7), 1);
    const pts = []; s.sig.forEach((v, t) => pts.push([F.X(t), F.Y(v)], [F.X(t + 1), F.Y(v)])); g.line(pts, "rgba(243,236,223,.62)", 1.4);
    g.line(L.avg.map((v, t) => [X(t), g.clamp(F.Y(v), F.y - 30, F.y + F.h + 30)]), g.phase(COOL, 0.25), 8); g.line(L.avg.map((v, t) => [X(t), g.clamp(F.Y(v), F.y - 30, F.y + F.h + 30)]), g.phase(COOL), 3); g.ctx.restore();
    halo(g, "on above here", F.x + F.w - 4, F.Y(HI) - 5, { size: 13, align: "right" }); halo(g, "off below here", F.x + F.w - 4, F.Y(LO) + 16, { size: 13, align: "right" });
    g.line([[X(now), F.y], [X(now), h - 14]], "rgba(243,236,223,.5)", 1); g.glow(X(now), g.clamp(F.Y(L.avg[now]), F.y, F.y + F.h), 18, COOL, 0.9); g.dot(X(now), F.Y(s.sig[now]), 4, g.ink);
    // what each lamp did
    [[L.fast, WARM], [L.slow, COOL]].forEach(([on, hue], i) => { const y = F.y + F.h + 18 + i * 22; on.forEach((v, t) => box(g, F.X(t) + 0.5, y, F.w / T - 1, 14, 2, v ? g.phase(hue, t <= now ? 1 : 0.4) : "rgba(200,190,215,.12)")); });
  },
  down: paint, drag: paint, up: (s) => { s.was = null; },
  read: (s) => [["Quick lamp, flips in 60 steps", s.L.fastFlips.length, s.L.fastFlips.length > 3 ? "wrong" : ""], ["Patient lamp, flips", s.L.slowFlips.length, s.L.slowFlips.length < 3 ? "still" : "wrong"]],
  say(s) {
    const f = s.L.fastFlips, p = s.L.slowFlips; if (s.eps > 1) return Math.max(...s.L.avg) > Math.max(...s.sig) + 1e-9 || Math.min(...s.L.avg) < Math.min(...s.sig) - 1e-9 ? "Past a speed of 1 the average overshoots: it leaves the range of the very numbers it is averaging." : "Past a speed of 1 the average is no longer guaranteed to stay inside the range of the signal.";
    if (s.kind === "step") return p.length ? `On one clean change the quick lamp wins. It answers at once, and the patient one is ${p[0] - f[0]} steps late.` : "On one clean change the quick lamp wins. This average is so slow that the patient lamp never notices.";
    if (!p.length && f.length) return `The signal crosses the middle line ${f.length} times and the quick lamp flips every time. The patient lamp never moves: its slow average stays inside the gap.`;
    if (s.kind === "spikes") return `Brief spikes fool the quick lamp ${f.length > 8 ? "again and again" : "sometimes"}. The patient one flips ${times(p.length)}, a little late, and only for lasting changes.`;
    return `The quick lamp flips ${times(f.length)}, the patient one ${p.length ? times(p.length) : "never"}. ${s.kind === "drawn" ? "Keep drawing: can you fool the patient lamp?" : "Draw on the signal to make your own evening."}`;
  },
};
function paint(s, g) { const F = s.F; if (!F || s.pointer.y < F.y - 12) return; const c = (v, a, b) => Math.min(b, Math.max(a, v)), t = c(Math.floor(F.invX(s.pointer.x)), 0, T - 1), v = c(F.invY(s.pointer.y), 0, 1), [t0, v0] = s.was || [t, v]; for (let k = Math.min(t, t0); k <= Math.max(t, t0); k++) s.sig[k] = t === t0 ? v : v0 + ((v - v0) * (k - t0)) / (t - t0); s.was = [t, v]; s.kind = "drawn"; s.head = t; }
