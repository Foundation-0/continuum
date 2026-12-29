// Importance of each light: l = λ·w·uᵀ(I + λS)⁻¹u with S = Σ w u uᵀ. The scores add up to the
// effective dimension tr(λS(I + λS)⁻¹), which stays strictly below 4, the number of directions.
import { again, ease, rng, TAU } from "./_g1.js";
export const START = [[3, 0, 0, 0, 2], [2, 2, 1, 0, 2], [2, -2, 1, 0, 1], [2, 1, -2, 0, 1], [1, 2, 0, 2, 1], [0, 0, 0, 3, 1]]; // u, then weight
export function solve(M, b) { const n = b.length, A = M.map((r, i) => [...r, b[i]]); for (let c = 0; c < n; c++) { let p = c; for (let r = c + 1; r < n; r++) if (Math.abs(A[r][c]) > Math.abs(A[p][c])) p = r; [A[c], A[p]] = [A[p], A[c]]; for (let r = 0; r < n; r++) if (r !== c) { const f = A[r][c] / A[c][c]; for (let k = c; k <= n; k++) A[r][k] -= f * A[c][k]; } } return A.map((r, i) => r[n] / r[i]); }
export function scores(P, lam) {
  const M = [0, 1, 2, 3].map((i) => [0, 1, 2, 3].map((j) => (i === j ? 1 : 0) + lam * P.reduce((t, p) => t + p[4] * p[i] * p[j], 0)));
  return P.map((p) => { const u = p.slice(0, 4), x = solve(M, u); return lam * p[4] * u.reduce((t, v, i) => t + v * x[i], 0); });
}
const fresh = (s) => { s.P = START.map((p) => [...p]); s.show = null; }, lam = (s) => 10 ** s.pow;

export default {
  controls: [
    { id: "pow", label: "Trust in the data, λ", min: -3, max: 3, step: 0.05, value: 0, fmt: (v) => (v >= 2 ? String(Math.round(10 ** v)) : (10 ** v).toPrecision(2)) },
    { type: "button", label: "Add a random light", act: (s) => { if (s.P.length >= 24) return; s.P.push([...Array.from({ length: 4 }, () => Math.round(s.rnd() * 6 - 3)), 1]); if (s.P.at(-1).slice(0, 4).every((v) => !v)) s.P.at(-1)[0] = 2; s.show?.push(0); } },
    { type: "button", label: "Back to six", act: fresh },
  ],
  init(s) { s.rnd = rng(11); s.turn = 0.5; s.tilt = 0.75; fresh(s); },
  draw(g, s) {
    const { w, h } = g, L = (s.L = scores(s.P, lam(s))); s.sum = L.reduce((a, b) => a + b, 0); s.show ??= L.map(() => 0); let busy = false;
    s.show = s.show.map((v, i) => { const x = ease(v, L[i], g.dt, 6); if (x !== L[i]) busy = true; return x; }); if (busy) again(s);
    const cx = w / 2, cy = h / 2 + 8, R = Math.min(w / 2 - (w > 500 ? 60 : 24), h / 2 - 50), n = L.length, thick = Math.max(9, R * 0.075), c = g.ctx, a0 = -Math.PI / 2;
    // the ring: a full circle would be 4
    g.ring(cx, cy, R, g.faint, 1); for (let k = 1; k < 4; k++) { const a = a0 + (k * TAU) / 4; g.line([[cx + (R - 12) * Math.cos(a), cy + (R - 12) * Math.sin(a)], [cx + (R + 12) * Math.cos(a), cy + (R + 12) * Math.sin(a)]], g.faint, 1); }
    let a = a0; const mid = [];
    s.show.forEach((v, i) => { const e = a + (v / 4) * TAU; mid.push((a + e) / 2); if (v > 1e-4) { c.beginPath(); c.arc(cx, cy, R, a + 0.012, Math.max(a + 0.012, e - 0.012)); c.strokeStyle = g.phase(i / n); c.lineWidth = thick; c.lineCap = "butt"; c.shadowColor = g.phase(i / n); c.shadowBlur = 28; c.stroke(); c.shadowBlur = 0; }
      const lx = (R + 38) * Math.cos((a + e) / 2), ly = (R + 34) * Math.sin((a + e) / 2); if (v > 0.16 && w > 500 && !(ly < 12 - R && Math.abs(lx) < 98)) g.text(v.toFixed(2), cx + lx, cy + ly + 5, { size: 14, mono: true, align: "center", color: g.ink }); a = e; });
    const tip = (t, r) => [cx + r * Math.cos(t), cy + r * Math.sin(t)]; g.line([tip(a0, R - 20), tip(a0, R + 20)], g.ink, 2); g.line([tip(a, R - 14), tip(a, R + 14)], g.ink, 1.5);
    g.text(4 - s.sum < 0.04 ? `4, still ${(4 - s.sum).toPrecision(2)} away` : "4, never reached", cx, cy - R - 26, { size: 14, align: "center", color: g.ink });
    // the lights: arrows in four dimensions, seen flat
    const C = Math.cos(s.turn), S = Math.sin(s.turn), D = Math.cos(s.tilt), E = Math.sin(s.tilt), k = (R - 46) / 3.3;
    s.at = s.P.map(([x, y, z, t]) => { return [cx + (C * y - S * x) * k, cy - (D * z + E * t) * k * 1.15]; });
    s.at.forEach(([x, y], i) => { const v = s.show[i], q = tip(mid[i], R - thick); g.line([[cx, cy], [x, y]], g.phase(i / n, 0.55), 1.5); c.beginPath(); c.moveTo(x, y); c.quadraticCurveTo((x + q[0]) / 2 + (cy - y) * 0.15, (y + q[1]) / 2 + (x - cx) * 0.15, q[0], q[1]); c.strokeStyle = g.phase(i / n, 0.28); c.lineWidth = 1; c.stroke(); });
    s.at.forEach(([x, y], i) => { const v = s.show[i]; g.glow(x, y, 12 + 62 * v * Math.min(1, R / 170), i / n, 0.95); g.dot(x, y, 2.5 + 6 * v, g.ink); if (s.P[i][4] > 1) g.text(`×${s.P[i][4]}`, x, y + 24, { size: 13, mono: true, align: "center", color: g.ink }); });
    g.dot(cx, cy, 2.5, g.dim);
  },
  down(s) { let best = 30, k = -1; (s.at || []).forEach(([x, y], i) => { const d = Math.hypot(x - s.pointer.x, y - s.pointer.y); if (d < best) { best = d; k = i; } }); if (k >= 0) { s.P[k][4]++; s.held = true; } else s.held = false; },
  drag(s, g, dx, dy) { if (!s.held) { s.turn += dx * 0.01; s.tilt += dy * 0.01; } },
  read: (s) => [["Importance, all lights together", s.sum.toFixed(4)], ["Gap left before 4", 4 - s.sum < 1e-4 ? (4 - s.sum).toExponential(1) : (4 - s.sum).toFixed(4), "moves"], ["Lights, counting copies", s.P.reduce((a, p) => a + p[4], 0)]],
  say(s) { const n = s.P.reduce((a, p) => a + p[4], 0), l = lam(s); return l < 0.02 ? "With λ this small every memory is faded almost to nothing. Raise it and the ring fills." : n > 12 ? `${n} lights now, yet their importance adds up to ${s.sum.toFixed(3)}. New ones mostly take share from the others, because there are just four directions to point in.` : l > 50 ? "However high λ goes, the ring never closes. The total stays strictly below 4, the number of directions." : `Each light's arc is how much it matters. Together they make ${s.sum.toFixed(3)} out of 4. Tap a light to add a copy and watch the others give way.`; },
};
