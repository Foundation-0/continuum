// Upgrading one wire cuts the end-to-end resistance by a share g = Gτ/(1+τ). Which ceilings G are possible for a given
// ratio ρ? Those under the tent min(ρ, 1/ρ), and a three-wire triangle with q = √(Gρ), p = G/q reaches each of them.
import { current, beam, green, reff } from "./_g2.js";
export const triangle = (rho, G) => { const q = Math.sqrt(G * rho), p = G / q; return { st: 1 / p - 1, sm: 1 / q - 1, tm: 1 }; };
export const tent = (rho) => Math.min(rho, 1 / rho), gain = (G, tau) => (G * tau) / (1 + tau);
// Measure a triangle from scratch: nodes s, m, t. Returns R₀, ρ, the voltages and the share saved by an upgrade.
export function measure({ st, sm, tm }, tau = 0) {
  const E = [[0, 1], [1, 2], [0, 2]], K = green(3, E, [sm, tm, st]), R0 = reff(K, 0, 2), Rw = reff(K, 0, 1), W = [sm + tau / Rw, tm, st], K2 = green(3, E, W), v = K2.map((r) => (r[0] - r[2]) / R0);
  return { R0, rho: Rw / R0, saved: 1 - reff(K2, 0, 2) / R0, i: E.map(([a, b], e) => W[e] * (v[a] - v[b]) * R0), W };
}
const gcd = (a, b) => (b ? gcd(b, a % b) : a), whole = (n) => Number.isInteger(Math.sqrt(n));
export const squareFraction = (a, b) => { const d = gcd(a, b); return whole(a / d) && whole(b / d); };
const LAT = []; for (let b = 1; b <= 9; b++) for (let a = 1; a <= 3 * b; a++) if (gcd(a, b) === 1) for (let d = 1; d <= 9; d++) for (let c = 1; c <= d; c++) if (gcd(c, d) === 1 && c * b <= a * d && c * a <= b * d) LAT.push({ rho: a / b, G: c / d, a, b, c, d, gold: squareFraction(a * c, b * d) });
const BRIDGE = { rho: 191 / 203, G: 27889 / 38773 }, put = (p) => (s) => { s.pt = { ...p }; }, legal = ({ rho, G }) => G <= tent(rho) + 1e-9;
const move = (s) => { const f = s.f; if (!f) return; let p = { rho: Math.max(0.03, Math.min(3, f.invX(s.pointer.x))), G: Math.max(0.02, Math.min(1, f.invY(s.pointer.y))) }; if (s.frac) p = { ...LAT.reduce((b, q) => { const d = Math.hypot(f.X(q.rho) - s.pointer.x, f.Y(q.G) - s.pointer.y); return d < b.d ? { ...q, dist: d, d } : b; }, { d: 1e9 }) }; s.pt = p; };

export default {
  live: true, touch: "none",
  controls: [
    { id: "tau", label: "Upgrade to the wire", min: 0, max: 12, step: 0.1, value: 3, fmt: (v) => v.toFixed(1) },
    { type: "button", label: "Copy a five-wire bridge", act: (s) => { s.set("frac", false); s.pt = { ...BRIDGE }; } }, { type: "button", label: "Ask for too much", act: (s) => { s.set("frac", false); s.pt = { rho: 0.45, G: 0.75 }; } },
    { id: "frac", type: "toggle", label: "Fractions only", value: false },
  ],
  init(s) { s.pt = { ...BRIDGE }; s.gone = [0, 0, 0]; },
  down(s) { s.hold = s.f && s.pointer.x < s.zone[0] && s.pointer.y < s.zone[1]; if (s.hold) move(s); }, drag(s) { if (s.hold) move(s); },
  draw(g, s) {
    const { w, h } = g, wide = w > 560, f = (s.f = wide ? g.frame(40, 30, w * 0.5, h - 76, [0, 3], [0, 1]) : g.frame(30, 24, w - 48, h * 0.4, [0, 3], [0, 1])); s.zone = wide ? [w * 0.56 + 8, h] : [w, h * 0.5];
    const { rho, G } = s.pt, ok = legal(s.pt), roof = Array.from({ length: 121 }, (_, i) => { const r = i / 40; return [f.X(r), f.Y(r ? tent(r) : 0)]; });
    for (let k = 10; k > 0; k--) g.fill([...roof.map(([x, y]) => [x, g.lerp(f.y + f.h, y, k / 10)]), [f.X(3), f.y + f.h]], g.phase(0.02, 0.022)); g.line(roof, g.phase(0.02, 0.25), 9); g.line(roof, g.phase(0.02), 2.2); g.axes(f);
    g.text("ceiling G", f.x + 8, f.y - 6, { size: 13 }); g.text("wire's resistance ÷ whole journey's", f.x + f.w, f.y + f.h + 19, { size: 13, align: "right" }); [["1", f.x - 8, f.Y(1) + 4, "right"], ["1", f.X(1), f.y + f.h + 17, "center"]].forEach(([t, x, y, a]) => (wide || a === "right") && g.text(t, x, y, { size: 13, align: a })); g.text("impossible", f.X(2.35), f.Y(0.82), { size: 15, align: "center", color: g.phase(0.25) });
    if (s.frac) for (const q of LAT) { const x = f.X(q.rho), y = f.Y(q.G); if (q.gold) { g.glow(x, y, 9, 0.02, 0.8); g.dot(x, y, 2.2, g.ink); } else g.dot(x, y, 1.6, "rgba(200,190,215,.32)"); }
    const grey = s.frac && s.pt.a && !s.pt.gold, px = f.X(rho), py = f.Y(G); g.dash([px, py], [px, f.y + f.h], g.dim); g.dash([px, py], [f.x, py], g.dim); g.glow(px, py, 34, ok ? 0.02 : 0.25, 1); g.dot(px, py, 6.5, g.ink); if (!ok) g.ring(px, py, 11, g.phase(0.25), 2);
    const c = triangle(rho, G), pan = wide ? [w * 0.62, 14, w * 0.37, h * 0.52] : [6, h * 0.54, w * 0.52, h * 0.44], low = wide ? 0.82 : 0.74, P = [[pan[0] + pan[2] * 0.14, pan[1] + pan[3] * low], [pan[0] + pan[2] * 0.5, pan[1] + pan[3] * (low - 0.62)], [pan[0] + pan[2] * 0.86, pan[1] + pan[3] * low]], E = [[0, 1], [1, 2], [0, 2]], val = [c.sm, c.tm, c.st];
    const m = ok && G < 1 - 1e-9 ? measure(c, s.tau) : null, top = Math.max(...val.map(Math.abs)), wid = (x) => 1.2 + 9 * Math.sqrt(Math.abs(x) / top);
    E.forEach(([a, b], e) => { if (val[e] < -1e-9) { g.line([P[a], P[b]], g.phase(0.25, 0.8), 1.5); g.dash(P[a], P[b], g.phase(0.25), 4); return; } if (Math.abs(val[e]) < 1e-9) return g.dash(P[a], P[b], g.faint, 1.5); g.line([P[a], P[b]], "rgba(200,190,215,.3)", wid(val[e]));
      if (e === 0) beam(g, P[a], P[b], 0.75, 0.25 + s.tau / 15, wid(val[0]) + 16); if (m) { s.gone[e] += m.i[e] * g.dt * 130; current(g, P[a], P[b], s.gone[e], e ? 0.02 : 0.75, 0.3 + Math.abs(m.i[e]), 5 + 7 * Math.sqrt(Math.abs(m.i[e])), 18); } });
    P.forEach(([x, y]) => { g.dot(x, y, 5.5, g.ground); g.ring(x, y, 5.5, g.ink, 1.8); }); g.text("start", P[0][0], P[0][1] + 24, { align: "center" }); g.text("end", P[2][0], P[2][1] + 24, { align: "center" });
    if (wide) g.text("upgraded wire", (P[0][0] + P[1][0]) / 2 - 16, (P[0][1] + P[1][1]) / 2 - 12, { color: g.phase(0.75), align: "right" }); if (!m && !ok) g.text("needs a negative wire", pan[0] + pan[2] / 2, P[0][1] + (wide ? 46 : 44), { align: "center", color: g.phase(0.25) });
    const k = wide ? g.frame(w * 0.64, h * 0.68, w * 0.32, h * 0.22, [0, 12], [0, 1]) : g.frame(w * 0.6, h * 0.63, w * 0.35, h * 0.26, [0, 12], [0, 1]); g.axes(k); g.dash([k.x, k.Y(G)], [k.x + k.w, k.Y(G)], ok ? g.phase(0.02) : g.phase(0.25)); g.text(wide ? "resistance saved" : "saved", k.x + 6, k.y - 6, { size: 13 }); g.text("upgrade", k.x + k.w, k.y + k.h + 18, { size: 13, align: "right" });
    if (ok) { g.plot(k, (x) => gain(G, x), 0, 12, g.phase(0.75), 2.2); g.glow(k.X(s.tau), k.Y(gain(G, s.tau)), 20, 0.75, 1); g.dot(k.X(s.tau), k.Y(gain(G, s.tau)), 4.5, g.ink); } s.grey = grey;
  },
  read: (s) => { const { rho, G } = s.pt, c = triangle(rho, G), ok = legal(s.pt), n = s.pt.a ? [`${s.pt.c}/${s.pt.d}`, `${s.pt.a}/${s.pt.b}`] : [G.toFixed(4), rho.toFixed(4)], k = 167; return [["Ceiling G", n[0], ok ? "still" : "moves"], ["Resistance ratio", n[1]], ["Triangle wires", s.pt.rho === BRIDGE.rho && G === BRIDGE.G ? [c.st, c.sm, c.tm].map((x) => Math.round(x * k)).join(" : ") : [c.st, c.sm, c.tm].map((x) => (Math.abs(x) < 1e-9 ? 0 : x).toFixed(2)).join(" : ")], ["Resistance saved now", ok ? `${(100 * gain(G, s.tau)).toFixed(1)}%` : "none"]]; },
  say: (s) => !legal(s.pt) ? "This point is above the tent. To get there, one side of the triangle would need a wire with negative conductance, so no passive network does it." : s.grey ? "Grey point. A network built only from fraction-valued wires can never land exactly here, because the product of the two numbers is not the square of a fraction." : s.frac ? "Gold points are reachable with fraction-valued wires. Grey ones are not, however large the network. Tap one." : s.pt.rho === BRIDGE.rho ? "One wire in a five-wire bridge has this ceiling, and three wires in the ratio 24 to 36 to 167 behave exactly the same. Drag the point anywhere under the tent." : `This triangle copies any network with these two numbers. However much you upgrade the wire, you save at most ${(100 * s.pt.G).toFixed(0)}% of the resistance.`,
};
