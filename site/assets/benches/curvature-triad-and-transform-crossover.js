// Walk off a straight street at right angles, twice, by the same distance, and join the ends.
// Curvature K: S = sin(√K u)/√K, C = cos(√K u) (hyperbolic when K < 0). The top corner has
// cos = −K·S(half base)·S(midline). Drawn in the angle-true (stereographic) chart.
import { toward } from "./_g5.js";
const root = (K) => Math.sqrt(Math.abs(K));
export const S = (K, u) => { const k = root(K); return k < 1e-4 ? u : (K > 0 ? Math.sin(k * u) : Math.sinh(k * u)) / k; };
export const C = (K, u) => (K > 0 ? Math.cos(root(K) * u) : Math.cosh(root(K) * u));
export const midline = (K, m, v) => { const k = root(K), T = S(K, v) / C(K, v) / C(K, m); return k < 1e-4 ? T : (K > 0 ? Math.atan(k * T) : Math.atanh(k * T)) / k; };
export const cornerCos = (K, m, mid) => -K * S(K, m) * S(K, mid);
export const legFor = (K, m, mid) => { const k = root(K), T = (S(K, mid) / C(K, mid)) * C(K, m); return k < 1e-4 ? T : (K > 0 ? Math.atan(k * T) : Math.atanh(k * T)) / k; };
export const chart = (K, u, v) => { const z = 1 + C(K, u) * C(K, v); return [(2 * S(K, u) * C(K, v)) / z, (2 * S(K, v)) / z]; };

const go = (K) => (s) => { s.goal = K; }, WALK = 33;
const box = (g) => ({ cx: g.w / 2, cy: g.h * (g.w > 620 ? 0.64 : 0.58), k: Math.min(g.w * 0.31, g.h * 0.42) });
const pull = (s, g) => { const { cx, cy, k } = box(g); s.m = g.clamp(Math.abs(s.pointer.x - cx) / k, 0.35, 1.15); s.v = g.clamp((cy - s.pointer.y) / k, 0.3, 1.15); };
export default {
  live: true, touch: "none",
  controls: [
    { type: "button", label: "Saddle", act: go(-1) }, { type: "button", label: "Table", act: go(0) }, { type: "button", label: "Ball", act: go(1) },
    { id: "bend", label: "Bend", min: -1, max: 1, step: 0.01, value: -1, fmt: (v) => (Math.abs(v) < 0.005 ? "flat" : `${v < 0 ? "saddle" : "ball"} ${Math.abs(v).toFixed(2)}`), act: (s) => { s.goal = s.K = s.bend; } },
    { type: "button", label: "Use the study's fractions", act: (s) => { const K = s.goal > 0.01 ? 1 : s.goal < -0.01 ? -1 : 0; s.goal = K; s.m = K > 0 ? Math.asin(3 / 5) : Math.asinh(3 / 4); s.v = legFor(K, s.m, K > 0 ? Math.asin(5 / 13) : Math.asinh(5 / 12)); } },
  ],
  init(s) { s.K = s.goal = -1; s.m = 1; s.v = 1; },
  down: pull, drag: pull,
  draw(g, s) {
    s.K = toward(s.K, s.goal, g.dt, 2.6); if (Math.abs(s.bend - s.K) > 0.006) queueMicrotask(() => s.set("bend", s.K));
    const K = Math.abs(s.K) < 1e-3 ? 0 : s.K, { cx, cy, k } = box(g), { m, v } = s, P = (u, y) => { const [a, b] = chart(K, u, y); return [cx + k * a, cy - k * b]; };
    const lim = K > 0 ? Math.min(2.6, (Math.PI / 2 - 0.02) / root(K)) : 2.6 + 1.6 * -Math.min(0, K), far = K > 0 ? Math.min(3.6, (Math.PI - 0.5) / root(K)) : 4.2;
    for (let i = -14; i <= 14; i++) { const u = i * 0.25, a = [], b = []; if (Math.abs(u) < far) { for (let j = -34; j <= 34; j++) a.push(P(u, (lim * j) / 34)); g.line(a, i ? "rgba(200,190,215,.17)" : "rgba(200,190,215,.26)", 1); } if (Math.abs(u) < lim && i) { for (let j = -40; j <= 40; j++) b.push(P((far * j) / 40, u)); g.line(b, "rgba(200,190,215,.1)", 1); } }
    if (K < 0) g.ring(cx, cy, (2 * k) / root(K), "rgba(200,190,215,.4)", 1);
    const base = []; for (let j = -50; j <= 50; j++) base.push(P((far * j) / 50, 0)); g.line(base, "rgba(243,236,223,.55)", 1.5);
    // The straight line joining the two ends: tan v = tan(midline)·C(u)
    const mid = midline(K, m, v), top = []; for (let j = -30; j <= 30; j++) { const u = (m * j) / 30; top.push(P(u, legFor(K, u, mid))); }
    const left = [], right = []; for (let j = 0; j <= 20; j++) { left.push(P(-m, (v * j) / 20)); right.push(P(m, (v * j) / 20)); }
    const low = []; for (let j = -20; j <= 20; j++) low.push(P((m * j) / 20, 0));
    g.fill([...low, ...right, ...top.slice().reverse(), ...left.slice().reverse()], "rgba(243,236,223,.05)");
    const c = (g.t * 0.36) % 1.35, u = Math.min(1, c), hue = K < 0 ? 0.55 : K > 0 ? 0.04 : 0.8, fade = c > 1.15 ? 1 - (c - 1.15) / 0.2 : 1;
    for (let i = 0; i < WALK; i++) { const x = -m + (2 * m * i) / (WALK - 1), tr = []; for (let j = 0; j <= 12; j++) tr.push(P(x, v * u * (j / 12))); g.line(tr, g.phase(hue, 0.55 * fade), 1.5); g.glow(...tr[12], Math.max(15, k * 0.11), hue, 0.95 * fade); }
    g.line(left, g.ink, 2.2); g.line(right, g.ink, 2.2); g.line(top, g.ink, 2.6); g.line(low, g.ink, 2.6);
    const cos = (s.cos = cornerCos(K, m, mid)), ang = (s.angle = (Math.acos(g.clamp(cos, -1, 1)) * 180) / Math.PI);
    for (const sg of [-1, 1]) { const o = P(sg * m, v), a = P(sg * m, v - 0.02), b = P(sg * (m - 0.02), legFor(K, m - 0.02, mid)), A = Math.atan2(a[1] - o[1], a[0] - o[0]), B = Math.atan2(b[1] - o[1], b[0] - o[0]), r = 30; let d = B - A; while (d > Math.PI) d -= 2 * Math.PI; while (d < -Math.PI) d += 2 * Math.PI;
      const arc = Array.from({ length: 17 }, (_, i) => [o[0] + r * Math.cos(A + (d * i) / 16), o[1] + r * Math.sin(A + (d * i) / 16)]); g.fill([o, ...arc], g.phase(hue, 0.35)); g.line(arc, g.ink, 1.5); g.dot(...o, 5);
      g.text(`${ang.toFixed(0)}°`, o[0] + sg * 14, o[1] - 14, { size: 19, color: g.ink, align: sg < 0 ? "right" : "left", weight: 600 });
      const q = P(sg * m, 0), n = 11; g.line([[q[0] - sg * n, q[1]], [q[0] - sg * n, q[1] - n], [q[0], q[1] - n]], g.ink, 1.2); }
    g.text("Drag a top corner", 16, 26, { size: 14 }); g.text("One straight street", cx, P(0, 0)[1] + 24, { size: 14, align: "center" });
  },
  read: (s) => [["Bottom corners", "90° and 90°"], ["Each top corner", `${s.angle.toFixed(1)}°`, Math.abs(s.angle - 90) < 0.05 ? "still" : "moves"], ["Cosine of the top corner", `${s.cos >= 0 ? "" : "−"}${Math.abs(s.cos).toFixed(4)}${Math.abs(s.cos - 5 / 16) < 1e-9 ? " = 5/16" : Math.abs(s.cos + 3 / 13) < 1e-9 ? " = −3/13" : ""}`]],
  say: (s) => s.K < -0.02 ? "On a saddle the walkers leave side by side, yet they drift apart. The top corners close up, sharper than a right angle." : s.K > 0.02 ? "On a ball the walkers leave side by side, yet they close in on each other. The top corners open wider than a right angle." : "On a table the walkers stay side by side, and four right angles make a perfect box. Bend the space a little and the box cannot exist.",
};
