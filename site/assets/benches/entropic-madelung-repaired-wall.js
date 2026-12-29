// Light piles up at the inner horizon of a perfectly round hole. For each law of gravity the crossing-light equations
// are integrated live (see _g6.js); the tear is R_VV, the tide along the infalling light. M = 1, β = 1/2, charge² = 0.9 for Einstein.
import { inflate, at, wall, rng, words } from "./_g6.js";
export const LAWS = { gr: { name: "Einstein", hue: 0.25 }, hay: { name: "Gentle wall", hue: 0.02 }, log: { name: "Logarithm wall", hue: 0.75 } };
const START = 12, END = 88, DOTS = 190;
export const outerHorizon = (kind) => { let r = 3.2; while (r > 0.9 && wall(kind, r, 1).F < 0) r -= 0.001; return r; };
export default {
  live: true,
  controls: [
    { id: "law", type: "choice", label: "Law of gravity", value: "gr", options: Object.entries(LAWS).map(([k, l]) => [k, l.name]), act: (s) => { if (s.auto) s.clock = 0; } },
    { id: "v", label: "Time", min: START, max: END, step: 0.5, value: START, fmt: (v) => v.toFixed(0), act: (s) => { s.auto = false; } },
    { type: "button", label: "Let time run", act: (s) => { s.auto = true; s.clock = 0; } },
  ],
  init(s) { s.auto = true; s.clock = 3.2; s.runs = {}; s.outer = { gr: outerHorizon("gr"), hay: outerHorizon("hay"), log: outerHorizon("log") }; const r = rng(3); s.kick = Array.from({ length: 512 }, () => r() * 2 - 1); s.top = {}; for (const q in LAWS) { s.top[q] = 0; for (let x = 0.7; x < s.outer[q]; x += 0.01) s.top[q] = Math.max(s.top[q], wall(q, x, 1).F); }
    s.dots = Array.from({ length: DOTS }, () => ({ q: r() * 6.283, age: r() * 9 })); },
  draw(g, s) {
    const next = Object.keys(LAWS).sort((a, b) => (b === s.law) - (a === s.law)).find((k) => !s.runs[k]); if (next) { s.runs[next] = inflate({ kind: next, end: END, dx: 0.2, dv: 0.1 }); s.redraw(); }
    if (s.auto) { s.clock += g.dt; s.set("v", START + (END - START) * g.clamp((s.clock % 13) / 10)); }
    const { w, h } = g, side = w > 560, L = LAWS[s.law], run = s.runs[s.law], ro = s.outer[s.law], ri = run.r, size = side ? Math.min(w * 0.5, h - 40) : Math.min(w * 0.92, h * (h < 400 ? 0.5 : 0.6)), cx = side ? w * 0.27 : w / 2, cy = side ? h / 2 - 8 : size / 2 + 8, k = size / 2 / ro;
    const row = (key) => at(run.rows, s.v, key); s.m = row("m"); s.tide = row("tidal"); const tear = g.clamp((Math.log10(s.tide) - 1) / 14), heat = g.clamp(Math.log10(s.m + 1) / 8 + 0.25);
    // The fabric: a web of circles and spokes, shaken (and past a point, snapped) where the tide is strong.
    const near = (r) => (r < ri ? 0.85 : Math.exp(-(((r - ri) / 0.22) ** 2))), at2 = (r, a, n) => { const e = tear * near(r) * 0.34, j = s.kick[(n * 7) % 512] * e, b = s.kick[(n * 13 + 5) % 512] * e * 0.8; const R = r + j + 0.02 * tear * Math.sin(g.t * 11 + n), A = a + b; return [cx + k * R * Math.cos(A), cy + k * R * Math.sin(A)]; };
    const thread = (n, node) => { let part = []; for (let q = 0; q <= n; q++) { const [r, a, id] = node(q), cut = tear * near(r) > 0.3 && s.kick[(id * 3 + 11) % 512] > 1.5 - 1.7 * tear; if (cut || q === n) { if (!cut) part.push(at2(r, a, id)); if (part.length > 1) g.line(part, near(r) * tear > 0.12 ? g.phase(L.hue, 0.75) : "rgba(225,215,235,.34)", 1.1); part = []; } else part.push(at2(r, a, id)); } };
    for (let i = 1; i <= 16; i++) for (let q = 0; q < 8; q++) thread(8, (z) => [ro * i / 16, (q * 8 + z) * Math.PI / 32, i * 64 + (q * 8 + z) % 64]);
    for (let a = 0; a < 32; a++) for (const z0 of [1, 6, 11]) thread(5, (z) => [ro * (z0 + z) / 16, a * Math.PI / 16, (z0 + z) * 64 + a * 2]);
    g.ring(cx, cy, ro * k, g.ink, 2);
    const F = (r) => Math.max(0, wall(s.law, r, 1).F) / s.top[s.law], drop = (d, dt) => { d.r = Math.max(ri, d.r - dt * 0.75 * F(d.r)); };
    for (const d of s.dots) { // light falling: dr/dv = f/2 up to a common speed, so it creeps up on the inner horizon
      d.age += g.dt; if (d.law !== s.law || d.age > 9) { if (d.age > 9) d.age = 0; d.law = s.law; d.r = ro * 0.985; for (let n = d.age * 12; n > 0; n--) drop(d, 1 / 12); } else drop(d, g.dt);
      const pile = Math.exp(-(d.r - ri) * 9); g.glow(cx + k * d.r * Math.cos(d.q), cy + k * d.r * Math.sin(d.q), g.lerp(8, 10 + 14 * heat, pile) * Math.min(1, size / 280), L.hue, g.lerp(0.8, 0.45 + 0.5 * heat, pile)); }
    g.ring(cx, cy, ri * k, g.ink, 1.4); g.ctx.fillStyle = "rgba(10,9,17,.82)"; g.ctx.beginPath(); g.ctx.roundRect(cx - 46, cy - 11, 92, 22, 11); g.ctx.fill(); g.text("inner horizon", cx, cy + 5, { size: 13, color: g.ink, align: "center" });
    const f = side ? g.frame(w * 0.59, 48, w * 0.36, h - 122, [START, END], [-16, 22]) : g.frame(20, size + 46, w - 40, h - size - 96, [START, END], [-16, 22]);
    g.text("How hard space is torn", f.x, f.y - 14, { size: 14, color: g.ink }); g.dash([f.x, f.Y(0)], [f.x + f.w, f.Y(0)], g.faint); g.line([[f.x, f.y + f.h], [f.x + f.w, f.y + f.h]], g.faint, 1);
    for (const [key, l] of Object.entries(LAWS)) { const R = s.runs[key]; if (!R) continue; const on = key === s.law, pts = []; for (const q of R.rows) { const e = Math.log10(q.tidal); if (e > 22 || q.v > (on ? s.v : END)) break; pts.push([f.X(q.v), f.Y(Math.max(-16, e))]); }
      g.line(pts, on ? g.ink : g.phase(l.hue, 0.4), on ? 2.4 : 1.3); if (on && pts.length) g.glow(...pts[pts.length - 1], 20, l.hue, 1); }
    if (f.h > 200) { g.text("Einstein", f.X(50), f.Y(18), { size: 13 }); g.text("gentle wall", f.x + f.w, f.Y(8.4), { size: 13, align: "right" }); g.text("logarithm wall", f.X(62), f.Y(-13), { size: 13, align: "right" }); }
    if (f.h > 60) g.text("harmless", f.x + f.w, f.Y(0) + 17, { size: 13, align: "right" }); g.text("time", f.x + f.w, f.y + f.h + 17, { size: 13, align: "right" });
    g.text("Only for a perfectly round, non-spinning hole", side ? w * 0.95 : w / 2, h - 12, { size: 13, align: side ? "right" : "center" });
  },
  read: (s) => [["Mass at the inner horizon", words(s.m)], ["Tear in space", s.tide < 1e-3 ? "almost none" : words(s.tide), s.tide > 10 ? "moves" : "still"]],
  say: (s) => s.law === "gr" ? `With Einstein's gravity the piled-up light becomes weight without limit: ${words(s.m)} times the hole's own mass by now, and space rips.` : s.law === "hay" ? "A gentle wall stops the runaway weight, but the tear still creeps up. It is slower and it never heals." : s.tide > 10 ? "The logarithm wall lets the tear rise for a while. Wait: gravity is about to switch off faster than the light piles up." : "The mass keeps growing, slowly and steadily, and yet the tear has gone. This holds only for a perfectly round hole that does not spin.",
};
