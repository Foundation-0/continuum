// One number t, two jobs. A balance weighs 1 + 1 against t + 1/t^2. Twelve points at the
// turns of (0, ±1, ±t) make a surface: the average of (cosine)^d against a perfect sphere's average.
import { blob, turn, still, label } from "./_g3.js";
import { PHI } from "../math.js";

export const twelve = (t) => { const k = 1 / Math.hypot(1, t); return [0, 1, 2].flatMap((c) => [1, -1].flatMap((a) => [1, -1].map((b) => { const v = [0, 0, 0]; v[(c + 1) % 3] = a * k; v[(c + 2) % 3] = b * t * k; return v; }))); };
export const roundness = (V, n, d) => { let s = 0; for (const v of V) s += (v[0] * n[0] + v[1] * n[1] + v[2] * n[2]) ** d; return ((d + 1) * s) / 12; };
export const carry = (t) => t + 1 / (t * t) - 2;
export const axisError = (t) => { const D = (t - 1 / t) ** 2 - 1; return (2 * D) / (15 * (D + 5)); }; // fourth powers, along an axis

export default {
  live: true,
  controls: [
    { id: "t", label: "The number t", min: 1, max: 3, step: 0.001, value: 2.4142, fmt: (v) => v.toFixed(3) },
    { type: "choice", id: "d", label: "Power of the roundness test", value: 4, options: [[4, "Fourth powers"], [6, "Sixth powers"]] },
    { type: "button", label: "Go golden, t = φ", act: (s) => { s.goal = PHI; } },
    { type: "button", label: "Silver, t = 1 + √2", act: (s) => { s.goal = 1 + Math.SQRT2; } },
  ],
  init(s) { s.B = blob(4); s.yaw = 0.5; s.pitch = 0.3; s.tilt = 0; s.goal = null; },
  drag: turn, down(s) { s.goal = null; },
  draw(g, s) {
    const { w, h } = g, wide = w > 540;
    if (s.goal) { const v = still() || Math.abs(s.goal - s.t) < 0.002 ? s.goal : s.t + (s.goal - s.t) * Math.min(1, g.dt * 3.5); if (v === s.goal) s.goal = null; s.t = v; queueMicrotask(() => s.set("t", v)); }
    const key = s.t + "," + s.d; if (s.key !== key) { s.key = key; s.V = twelve(s.t); s.gold = Math.abs(s.t - PHI) < 5e-4; s.B.shape((n) => (s.gold && s.d === 4 ? 1 : 1 + (roundness(s.V, n, s.d) - 1) * 1.4), (r) => (r - 1) * 2.6); s.axis = roundness(s.V, [1, 0, 0], s.d); }
    if (!s.pointer.down && !still()) s.yaw += g.dt * 0.2;
    // The twelve points and the surface they make.
    const cx = wide ? w * 0.69 : w / 2, cy = wide ? h * 0.5 : h * 0.33, sc = wide ? Math.min(w * 0.2, h * 0.34) : Math.min(w * 0.28, h * 0.22), cam = { cx, cy, scale: sc, yaw: s.yaw, pitch: s.pitch }, V = g.view3(cx, cy, sc, s.yaw, s.pitch), P = s.V.map((v) => [V(v.map((x) => x * 1.34)), V(v)]);
    const pin = ([a, b]) => { g.line([b, a], g.phase(0, a[2] > 0 ? 0.8 : 0.35), 1); g.glow(a[0], a[1], 15, 0, a[2] > 0 ? 1 : 0.4); };
    for (const p of P) if (p[0][2] < 0) pin(p); s.B.draw(g, cam, { lines: s.gold && s.d === 4 ? [] : [-0.7, -0.5, -0.3, -0.1, 0.1, 0.3, 0.5, 0.7] }); for (const p of P) if (p[0][2] >= 0) pin(p);
    // The balance.
    const f = carry(s.t), u = wide ? Math.min(62, h * 0.12) : Math.min(44, h * 0.078), bx = wide ? w * 0.22 : w / 2, by = wide ? h * 0.36 : h * 0.665, arm = wide ? w * 0.13 : w * 0.24, want = Math.max(-0.32, Math.min(0.32, f * 1.3));
    s.tilt += (want - s.tilt) * (still() ? 1 : Math.min(1, g.dt * 5)); const a = s.tilt, sw = still() ? 0 : Math.sin(g.t * 1.7) * 0.004, L = [bx - arm * Math.cos(a + sw), by - arm * Math.sin(a + sw)], R = [bx + arm * Math.cos(a + sw), by + arm * Math.sin(a + sw)], drop = u * 2.35, foot = by + drop + u * 0.8;
    g.line([[bx, by], [bx, foot]], g.dim, 2); g.line([[bx - u * 0.6, foot], [bx + u * 0.6, foot]], g.dim, 2); g.line([L, R], g.ink, 3); g.dot(bx, by, 5, g.ink);
    const box = (x, y, k, hue, txt) => { const q = u * Math.sqrt(k) * 0.78; g.ctx.fillStyle = g.phase(hue, 0.28); g.ctx.fillRect(x, y - q, q, q); g.ctx.strokeStyle = g.phase(hue); g.ctx.lineWidth = 1.5; g.ctx.strokeRect(x, y - q, q, q); if (q > 24) g.text(txt, x + q / 2, y - q / 2 + 5, { size: 14, align: "center", color: g.ink }); return q; };
    for (const [e, items] of [[L, [[1, 0.75, "1"], [1, 0.75, "1"]]], [R, [[s.t, 0, "t"], [1 / s.t ** 2, 0.25, "1/t²"]]]]) { const y = e[1] + drop, pan = u * 1.0; g.line([[e[0] - pan, y], e, [e[0] + pan, y]], g.faint, 1); g.line([[e[0] - pan, y], [e[0] + pan, y]], g.ink, 2.5); const W = items.reduce((q, [k]) => q + u * Math.sqrt(k) * 0.78, 0); let x = e[0] - W / 2; for (const [k, hue, t] of items) x += box(x, y - 1.5, k, hue, t); }
    const even = Math.abs(f) < 1e-3; label(g, even ? "1 + 1 = t + 1/t²" : f > 0 ? "1 + 1 < t + 1/t²" : "1 + 1 > t + 1/t²", bx, foot + 22, { size: 16, align: "center", color: even ? g.ink : g.dim });
  },
  read: (s) => [["t + 1/t²", (s.t + 1 / s.t ** 2).toFixed(4), Math.abs(carry(s.t)) < 1e-3 ? "still" : ""], ["Roundness along an axis", s.gold && s.d === 4 ? "1 exactly" : s.axis.toFixed(4), s.gold && s.d === 4 ? "still" : "moves"], ["Perfectly round is", "1"]],
  say(s) { if (s.gold && s.d === 4) return "The golden ratio. The balance levels, so two can be written as one big unit and one small one: 10.01 in base φ. At the same moment twelve points become perfectly even to fourth powers.";
    if (s.gold) return "Even the golden shape has a limit. Ask with sixth powers and the twelve points give themselves away.";
    if (s.t < 1.001) return "At t = 1 the balance also levels, because the trade is trivial, but the shape is not round. Above 1 there is only one other place.";
    if (s.d === 6) return "Sixth powers: no value of t makes this shape perfectly round.";
    return `${carry(s.t) > 0 ? "Too heavy on the right" : "Too light on the right"}, and the shape is lumpy. Slide t and find the one place above 1 where both problems vanish together.`; },
};
