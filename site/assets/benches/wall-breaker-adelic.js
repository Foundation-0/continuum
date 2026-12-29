// Flow through each wire is g·|ΔV|^(r-1), signed. At r = 2 the unit star equals the triangle with g = 1/3 on every
// push. At r = 3 the two pushes shown rule out every triangle: some meter must be off by at least (10√2 - 14)/5.
import { beam, current } from "./_g2.js";
export const PUSH = { A: [1, 0, 0], B: [1, -1, 0] }, law = (d, r) => Math.sign(d) * Math.abs(d) ** (r - 1);
export function star(V, r) { let a = Math.min(...V), b = Math.max(...V); for (let i = 0; i < 60; i++) { const u = (a + b) / 2; if (V.reduce((q, v) => q + law(v - u, r), 0) > 0) a = u; else b = u; } return { u: a, I: V.map((v) => law(v - a, r)) }; }
export const triangle = ([x, y, z], [g12, g23, g31], r) => { const p = g12 * law(x - y, r), q = g23 * law(y - z, r), t = g31 * law(z - x, r); return { edges: [p, q, t], I: [p - t, q - p, t - q] }; };
export const errors = (G, r) => Object.values(PUSH).flatMap((V) => { const s = star(V, r).I; return triangle(V, G, r).I.map((x, i) => x - s[i]); });
export const FLOOR = (10 * Math.SQRT2 - 14) / 5, mismatch = (G, r) => Math.max(...errors(G, r).map(Math.abs));
export const BEST = { 2: [1 / 3, 1 / 3, 1 / 3], 3: [0.2, 0.19, 3 - 2 * Math.SQRT2] };
const wires = (s) => [s.g12, s.g23, s.g31], tune = (s, G) => ["g12", "g23", "g31"].forEach((k, i) => s.set(k, G[i])), R = (id, label) => ({ id, label, min: 0, max: 0.6, step: 0.002, value: 1 / 3, fmt: (v) => v.toFixed(3) });

export default {
  live: true,
  controls: [{ id: "r", type: "choice", label: "Law of flow", value: 3, options: [[2, "Ordinary wires"], [3, "Bent law"]] }, R("g12", "Wire 1 to 2"), R("g23", "Wire 2 to 3"), R("g31", "Wire 3 to 1"), { type: "button", label: "Best possible triangle", act: (s) => tune(s, BEST[s.r]) }],
  init(s) { s.push = "A"; s.gone = Array(6).fill(0); s.bars = Array(6).fill(0); }, down(s) { s.push = s.push === "A" ? "B" : "A"; },
  draw(g, s) {
    const { w, h } = g, wide = w > 560, V = PUSH[s.push], S = star(V, s.r), T = triangle(V, wires(s), s.r), rad = Math.min(w * 0.17, h * 0.21), cy = h * (wide ? 0.38 : 0.34), fmt = (x) => (Math.abs(x) < 5e-4 ? 0 : x).toFixed(3).replace("-", "−"), lit = (v) => 0.2 + 0.4 * (v + 1);
    [["Star", w * 0.26, 0.02, S], ["Triangle", w * 0.74, 0.75, T]].forEach(([name, cx, hue, Z], k) => {
      const bw = w * 0.455, box = [[cx - bw / 2, 34], [cx + bw / 2, 34], [cx + bw / 2, cy + rad + 40], [cx - bw / 2, cy + rad + 40]]; g.fill(box, "rgba(170,160,210,.045)"); g.line(box, g.faint, 1, true); g.text(name, cx, 24, { align: "center", color: g.phase(hue), size: 17 });
      const P = [0, 1, 2].map((i) => { const a = -Math.PI / 2 + (i * 2 * Math.PI) / 3; return [cx + rad * Math.cos(a), cy + rad * Math.sin(a)]; }), O = [cx, cy], segs = k ? [[0, 1, Z.edges[0], s.g12], [1, 2, Z.edges[1], s.g23], [2, 0, Z.edges[2], s.g31]] : [0, 1, 2].map((i) => [i, -1, Z.I[i], 1]);
      segs.forEach(([a, b, I, c], e) => { const p = P[a], q = b < 0 ? O : P[b], n = e + 3 * k; g.line([p, q], "rgba(200,190,215,.32)", k ? 1 + 11 * c : 4); beam(g, p, q, hue, 0.12 + Math.abs(I), 24); s.gone[n] += I * g.dt * 110; current(g, p, q, s.gone[n], hue, Math.abs(I) > 1e-4 ? 0.35 + Math.abs(I) : 0, 5 + 8 * Math.sqrt(Math.abs(I)), 18); });
      if (!k) { g.glow(...O, 26, hue, lit(S.u)); g.dot(...O, 4, g.ink); }
      P.forEach(([x, y], i) => { g.glow(x, y, 32, hue, lit(V[i])); g.dot(x, y, 8, g.ground); g.ring(x, y, 8, g.ink, 1.6); g.text(String(i + 1), x, y + 0.5, { size: 13, align: "center", base: "middle", color: g.ink }); const o = Math.abs(Z.I[i] - (k ? S : T).I[i]) > 0.002; g.text(fmt(Z.I[i]), x + (i ? 0 : 14), y + (i ? 26 : -4), { mono: true, size: 13, align: i ? "center" : "left", color: o ? g.phase(0.25) : g.ink }); });
    });
    const err = errors(wires(s), s.r), y0 = cy + rad + 40, f = { x: wide ? 40 : 14, w: w - (wide ? 80 : 28), y: y0 + 34, h: h - y0 - 62 }, mid = f.y + f.h / 2, lim = 0.4, H = (e) => (Math.sign(e) * Math.sqrt(Math.min(1, Math.abs(e) / lim)) * f.h) / 2, fl = s.r === 3 ? H(FLOOR) : 0;
    g.text(wide ? "How far each meter on the triangle is off" : "how far each meter is off", w / 2, y0 + 22, { align: "center", color: g.ink }); if (fl) { g.fill([[f.x, mid - fl], [f.x + f.w, mid - fl], [f.x + f.w, mid + fl], [f.x, mid + fl]], "rgba(243,236,223,.07)"); g.dash([f.x, mid - fl], [f.x + f.w, mid - fl], g.dim); g.dash([f.x, mid + fl], [f.x + f.w, mid + fl], g.dim); } g.line([[f.x, mid], [f.x + f.w, mid]], g.ink, 1.4);
    const worst = Math.max(...err.map(Math.abs)); err.forEach((e, i) => { s.bars[i] += (e - s.bars[i]) * Math.min(1, g.dt * 12); const x = f.x + ((i + 0.5 + (i > 2 ? 0.12 : -0.12)) / 6) * f.w, v = H(s.bars[i]), hot = Math.abs(e) >= FLOOR - 1e-4, on = (i < 3) === (s.push === "A"), b = Math.min(26, f.w / 14); g.fill([[x - b, mid], [x - b, mid - v], [x + b, mid - v], [x + b, mid]], g.phase(hot ? 0.25 : 0.75, on ? 0.85 : 0.45)); if (worst > 0.002 && Math.abs(e) === worst) g.glow(x, mid - v, 26, 0.25, 0.7); g.text(String((i % 3) + 1), x, f.y + f.h + 20, { size: 13, align: "center", color: on ? g.ink : g.dim }); });
    g.dash([w / 2, f.y], [w / 2, f.y + f.h + 20], g.dim); ["A", "B"].forEach((p, i) => g.text(wide ? `push ${p}${s.push === p ? ", shown above" : ", tap to show"}` : `push ${p}`, i ? f.x + f.w : f.x, y0 + 22, { size: 13, align: i ? "right" : "left", color: s.push === p ? g.ink : g.dim }));
  },
  read: (s) => { const m = mismatch(wires(s), s.r); return [["Largest mismatch", m < 1e-3 ? "0" : m.toFixed(3), m < 1e-3 ? "still" : "moves"], ["No triangle does better than", s.r === 3 ? FLOOR.toFixed(3) : "0"]]; },
  say: (s) => { const m = mismatch(wires(s), s.r); return s.r === 2 ? (m < 1e-3 ? "Doubling the push doubles the flow, and a triangle with three equal wires of one third copies the star perfectly. Nobody outside could tell." : "With ordinary wires a perfect copy exists. Set all three wires to one third and every meter agrees.") : m < FLOOR + 0.002 ? "This is as close as any triangle can get. The worst bars sit on the edge of the pale band, and no choice of wires pulls them all further in." : "Doubling the push now gives four times the flow. Tune the three wires as you like, some meter always gives the triangle away. Tap to change the push."; },
};
