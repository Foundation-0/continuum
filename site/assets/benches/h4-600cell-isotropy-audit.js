// Three families of directions from the 600-cell (12 corners, 30 edge middles, 20 face centres).
// The blob's radius is the weighted average of (cosine)^d in each direction, against a perfect sphere's average.
import { blob, turn, unit, dot, still, label } from "./_g3.js";
import { PHI } from "../math.js";

const add = (...v) => unit(v[0].map((_, i) => v.reduce((s, x) => s + x[i], 0)));
export const corners = [0, 1, 2].flatMap((k) => [1, -1].flatMap((a) => [1, -1].map((b) => { const v = [0, 0, 0]; v[(k + 1) % 3] = a; v[(k + 2) % 3] = b * PHI; return unit(v); })));
const near = (a, b) => Math.abs(dot(a, b) - 1 / Math.sqrt(5)) < 1e-9;
export const edges = corners.flatMap((a, i) => corners.slice(i + 1).filter((b) => near(a, b)).map((b) => add(a, b)));
export const faces = corners.flatMap((a, i) => corners.flatMap((b, j) => (j > i && near(a, b) ? corners.slice(j + 1).filter((c) => near(a, c) && near(b, c)).map((c) => add(a, b, c)) : [])));
// Average in direction n divided by the sphere's average: 1 everywhere means no preferred direction.
export function bias(n, d, [wc, we, wf]) {
  let s = 0; for (const [F, w] of [[corners, wc], [edges, we], [faces, wf]]) if (w) for (const v of F) s += w * (v[0] * n[0] + v[1] * n[1] + v[2] * n[2]) ** d;
  return ((d + 1) * s) / (12 * wc + 30 * we + 20 * wf);
}
const mix = (e, f) => (s) => { s.set("e", e); s.set("f", f); };

export default {
  live: true,
  controls: [
    { type: "button", label: "Corners alone", act: mix(0, 0) },
    { type: "button", label: "Corners and edges 25 : 32", act: mix(32 / 25, 0) },
    { type: "button", label: "All three 625 : 512 : 243", act: mix(512 / 625, 243 / 625) },
    { id: "e", label: "Weight per edge middle", min: 0, max: 2, step: 0.0001, value: 0, fmt: (v) => v.toFixed(3) },
    { id: "d", label: "Power of the direction test", min: 2, max: 14, step: 2, value: 6 },
    { id: "f", label: "Weight per face centre", min: 0, max: 2, step: 0.0001, value: 0, fmt: (v) => v.toFixed(3) },
  ],
  init(s) { s.B = blob(4); s.yaw = 0.5; s.pitch = 0.35; s.R = null; s.V = null; },
  drag: turn,
  draw(g, s) {
    const { w, h } = g, key = [s.d, s.e, s.f].join();
    if (s.key !== key) { s.key = key; s.goal = s.B.dirs.map((n) => bias(n, s.d, [1, s.e, s.f]) - 1); { const all = [...s.goal, ...[...corners, ...edges, ...faces].map((n) => bias(n, s.d, [1, s.e, s.f]) - 1)]; s.lo = Math.min(...all); s.hi = Math.max(...all); } const m = Math.max(-s.lo, s.hi); s.even = m < 1e-9; s.zoom = s.even ? 1 : m < 0.007 ? 40 : m < 0.025 ? 14 : m < 0.07 ? 6 : 1.6; s.goal = s.goal.map((x) => (s.even ? 0 : x * s.zoom)); s.now ??= s.goal.slice(); }
    let gap = 0; const u = still() ? 1 : Math.min(1, g.dt * 6); for (let i = 0; i < s.goal.length; i++) { const q = s.goal[i] - s.now[i]; gap = Math.max(gap, Math.abs(q)); s.now[i] += q * u; }
    if (gap > 1e-4 || s.drawn !== key) { s.drawn = key; s.B.shape((_, i) => 1 + s.now[i], (r) => (r - 1) * 3.2); }
    if (!s.pointer.down && !still()) s.yaw += g.dt * 0.16;
    const scale = Math.min(w, h) * 0.3, cam = { cx: w / 2, cy: h / 2, scale, yaw: s.yaw, pitch: s.pitch }, V = g.view3(cam.cx, cam.cy, scale, s.yaw, s.pitch), at = [];
    for (const [F, k, hue] of [[corners, 1, 0], [edges, s.e, 0.3], [faces, s.f, 0.55]]) if (k > 0.001) for (const v of F) at.push([V(v.map((x) => x * 1.36)), V(v.map((x) => x * 0.9)), k, hue]);
    const pin = ([a, b, k, hue]) => { g.line([b, a], g.phase(hue, a[2] > 0 ? 0.7 : 0.3), 1); g.glow(a[0], a[1], 9 + 9 * Math.sqrt(k), hue, a[2] > 0 ? 1 : 0.45); };
    for (const p of at) if (p[0][2] < 0) pin(p); s.B.draw(g, cam, { lines: gap < 0.5 && !s.even ? [-0.72, -0.48, -0.24, -0.08, 0.08, 0.24, 0.48, 0.72, 0.96] : [] }); for (const p of at) if (p[0][2] >= 0) pin(p);
    if (!s.even) label(g, s.zoom === 1.6 ? "bumps drawn 1.6 times larger" : `bumps drawn ${s.zoom} times larger`, w / 2, h - 12, { size: 13, align: "center" });
  },
  read: (s) => [["Weakest direction", s.even ? "1 exactly" : (1 + s.lo).toFixed(4), s.even ? "still" : ""], ["Strongest direction", s.even ? "1 exactly" : (1 + s.hi).toFixed(4), s.even ? "still" : "moves"], ["Perfectly fair would be", "1"]],
  say(s) { const three = Math.abs(s.e - 0.8192) < 1e-6 && Math.abs(s.f - 0.3888) < 1e-6;
    if (s.even && s.d <= 4) return "At this low power every mix looks perfectly round. Raise the power to ask a sharper question.";
    if (s.even) return `Perfectly round at power ${s.d}. With these weights the hop directions hide the grid completely${s.d < 10 ? ". Raise the power to see how long the disguise holds" : ""}.`;
    if (three) return `The best recipe holds through power 11, then at power ${s.d} the grid shows through again, faintly.`;
    return `Amber bulges are favoured directions, teal hollows are neglected ones. A wave stepping along these spokes would feel the difference at power ${s.d}.`; },
};
