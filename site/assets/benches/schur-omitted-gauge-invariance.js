// Y = X + γZ exactly, with covariance [[2, b], [b, 2]] for X and Z. Forgetting Z shifts the fitted slope by γb/2
// and leaves an extra squared error γ²(4 - b²)/2. The sample is whitened, so the dots obey both formulas exactly.
import { glide } from "./_g2.js";
const A = 2, C = 2, BETA = 1, N = 420;
export const biasedSlope = ({ a = A, b, beta = BETA, gamma }) => beta + (gamma * b) / a;
export const excess = ({ a = A, b, c = C, gamma }) => (gamma * gamma * (a * c - b * b)) / a;
// Unit-covariance disc of points, then sheared to the wanted covariance.
export function disc(n = N) {
  const p = Array.from({ length: n }, (_, i) => { const r = 2 * Math.sqrt((i + 0.5) / n), t = i * 2.399963; return [r * Math.cos(t), r * Math.sin(t)]; });
  const m = [0, 1].map((k) => p.reduce((a, q) => a + q[k], 0) / n); p.forEach((q) => { q[0] -= m[0]; q[1] -= m[1]; });
  const xx = p.reduce((a, q) => a + q[0] * q[0], 0) / n, xy = p.reduce((a, q) => a + q[0] * q[1], 0) / n; p.forEach((q) => { q[1] -= (xy / xx) * q[0]; q[0] /= Math.sqrt(xx); });
  const yy = p.reduce((a, q) => a + q[1] * q[1], 0) / n; p.forEach((q) => (q[1] /= Math.sqrt(yy))); return p;
}
export const cloud = (base, { b, gamma }) => base.map(([p, q]) => { const x = Math.sqrt(A) * p, z = (b / A) * x + Math.sqrt(C - (b * b) / A) * q; return [x, BETA * x + gamma * z, z]; });
export const fit = (pts) => { const sxy = pts.reduce((a, [x, y]) => a + x * y, 0), sxx = pts.reduce((a, [x]) => a + x * x, 0), k = sxy / sxx; return { slope: k, mse: pts.reduce((a, [x, y]) => a + (y - k * x) ** 2, 0) / pts.length }; };
const make = (s) => { s.pts = cloud(s.base, { b: s.b, gamma: s.gamma }); };

export default {
  live: true,
  controls: [
    { id: "forget", type: "toggle", label: "Forget Z", value: false },
    { id: "gamma", label: "Strength of the hidden cause Z", min: -1.5, max: 1.5, step: 0.05, value: 1, fmt: (v) => v.toFixed(2), act: make },
    { id: "b", label: "Overlap between X and Z", min: -1.8, max: 1.8, step: 0.05, value: 1, fmt: (v) => v.toFixed(2), act: make },
    { type: "button", label: "No overlap", act: (s) => { s.set("b", 0); make(s); } },
  ],
  init(s) { s.base = disc(); make(s); s.f = 0; s.yaw = -0.72; s.pitch = 0.3; },
  drag(s, g, dx, dy) { s.yaw = g.clamp(s.yaw + dx * 0.007, -1.35, 1.35); s.pitch = g.clamp(s.pitch + dy * 0.005, -0.2, 0.9); },
  draw(g, s) {
    s.f = glide(s.f, +s.forget, g.dt, 3.5); const { w, h } = g, u = 1 - s.f, WALL = -3.6, ky = 0.62;
    const V0 = g.view3(w / 2, h * (w > 560 ? 0.5 : 0.53), Math.min(w / g.lerp(7.6, 8.6, u), h / (7.9 + 0.7 * u)), (s.yaw + 0.1 * Math.sin(g.t * 0.35)) * u, s.pitch * u, 16), V = ([x, y, z]) => V0([x, y, z + 1.7]), wall = (x, y) => V([x, y * ky, WALL]);
    const k = biasedSlope(s), X = 3.5, Y = 4.9, seg = (m) => { const e = Math.min(X, Y / Math.max(0.01, Math.abs(m))); return [wall(-e, -m * e), wall(e, m * e)]; };
    const frame = [wall(-X, -Y), wall(X, -Y), wall(X, Y), wall(-X, Y)]; g.fill(frame, "rgba(150,140,190,.07)"); g.line(frame, g.faint, 1, true); g.line([wall(-X, 0), wall(X, 0)], g.faint, 1); g.line([wall(0, -Y), wall(0, Y)], g.faint, 1);
    const hue = (z) => 0.25 - g.clamp(z / 2.83, -1, 1) * 0.25;
    for (const [x, y, z] of s.pts) { const [a, b] = wall(x, y); g.dot(a, b, 1.7 + s.f * 0.6, g.phase(hue(z), 0.3 + 0.45 * s.f)); }
    g.line(seg(BETA), g.phase(0.75), 1.6); g.line(seg(k), g.ink, 3);
    if (u > 0.02) { // the full picture: every dot lies on one tilted sheet
      const rim = Array.from({ length: 60 }, (_, i) => { const t = (i * Math.PI) / 30, x = 2.83 * Math.cos(t), z = (s.b / A) * x + Math.sqrt(C - (s.b * s.b) / A) * 2 * Math.sin(t); return V([x, (x + s.gamma * z) * ky, z]); }); g.fill(rim, `rgba(243,236,223,${0.05 * u})`); g.line(rim, `rgba(243,236,223,${0.4 * u})`, 1, true);
      s.pts.forEach(([x, y, z], i) => { const p = V([x, y * ky, g.lerp(z, WALL, s.f)]); if (i % 21 === 0) g.dash(p, wall(x, y), `rgba(200,190,215,${0.3 * u})`); g.glow(p[0], p[1], 7, hue(z), 0.75 * u + 0.1); });
    }
    const T = (t, x, y, o) => g.text(t, x, y, { size: 14, ...o }); T(u > 0.5 ? "bright dots: Z included" : "Z is hidden, only its colour is left", 14, 24, { color: g.ink }); T(u > 0.5 ? "faint dots: their shadow with Z forgotten" : "colour: high Z amber, low Z violet", 14, 43);
    g.line([[14, h - 38], [38, h - 38]], g.ink, 3); T("line fitted without Z", 46, h - 33); g.line([[14, h - 18], [38, h - 18]], g.phase(0.75), 1.6); T("true effect of X", 46, h - 13);
  },
  read: (s) => [["True slope", BETA.toFixed(2)], ["Slope fitted without Z", biasedSlope(s).toFixed(2), Math.abs(s.gamma * s.b) < 1e-9 ? "still" : "moves"], ["Extra squared error", excess(s).toFixed(2)]],
  say: (s) => Math.abs(s.gamma) < 1e-9 ? "Z has no effect here, so forgetting it costs nothing at all. The slope is right and the extra error is zero." : Math.abs(s.b) < 1e-9 ? "Z shares nothing with X, so the slope comes out right. The scatter around it stays, because Z still matters." : s.forget ? `With Z forgotten the dots smear into a cloud, and the best line has slope ${biasedSlope(s).toFixed(2)}. The true effect of X is 1.` : `With Z in the picture every dot lies on one flat sheet, with no error at all. Its shadow on the back wall is a smear, and the line through it tilts to ${biasedSlope(s).toFixed(2)} when the truth is 1.`,
};
