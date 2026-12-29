// Two substances react and spread: d(u,v)/dt = J(u,v) + D·spread(u,v), J = [[2,1],[−7,−3]], with −u³ added as an
// illustration so growth levels off. Below: how fast a ripple of each fineness q grows, from J − qD.
import { still } from "./_g4.js";
export const J = [[2, 1], [-7, -3]], CRITICAL = 2 + Math.sqrt(7) / 2, EVEN = 1 / 2;
export const spread = (s) => (s.kind === "rho" ? [[1, 0], [0, s.rho]] : [[1, EVEN], [s.kind === "sym" ? EVEN : -EVEN, 1]]);
export function growth(q, D) { const a = J[0][0] - q * D[0][0], b = J[0][1] - q * D[0][1], c = J[1][0] - q * D[1][0], d = J[1][1] - q * D[1][1], t = a + d, k = t * t - 4 * (a * d - b * c); return k > 0 ? (t + Math.sqrt(k)) / 2 : t / 2; }
export function band(D) { // the q for which det(J − qD) < 0
  const A = D[0][0] * D[1][1] - D[0][1] * D[1][0], B = J[0][0] * D[1][1] + J[1][1] * D[0][0] - J[0][1] * D[1][0] - J[1][0] * D[0][1], C = 1, k = B * B - 4 * A * C; return B > 0 && k > 0 ? [(B - Math.sqrt(k)) / (2 * A), (B + Math.sqrt(k)) / (2 * A)] : null;
}
const DT = 0.02;
function step(s, times) {
  const { nx, ny } = s, [[p, q], [r, t]] = spread(s); let { u, v, U, V } = s;
  while (times--) {
    for (let j = 0; j < ny; j++) { const up = (j ? j - 1 : ny - 1) * nx, dn = (j < ny - 1 ? j + 1 : 0) * nx, o = j * nx;
      for (let i = 0; i < nx; i++) { const l = i ? i - 1 : nx - 1, m = i < nx - 1 ? i + 1 : 0, a = u[o + i], b = v[o + i], La = u[o + l] + u[o + m] + u[up + i] + u[dn + i] - 4 * a, Lb = v[o + l] + v[o + m] + v[up + i] + v[dn + i] - 4 * b; U[o + i] = a + DT * (2 * a + b - a * a * a + p * La + q * Lb); V[o + i] = b + DT * (-7 * a - 3 * b + r * La + t * Lb); } }
    [u, U, v, V] = [U, u, V, v];
  }
  Object.assign(s, { u, v, U, V });
}
const specks = (s, amp) => { for (let i = 0; i < s.u.length; i++) { s.u[i] += amp * (Math.random() - 0.5); s.v[i] += amp * (Math.random() - 0.5); } };
const grid = (s, nx, ny) => { Object.assign(s, { nx, ny, u: new Float64Array(nx * ny), v: new Float64Array(nx * ny), U: new Float64Array(nx * ny), V: new Float64Array(nx * ny), shot: null }); specks(s, 0.6); step(s, 1500); };

export default {
  live: true,
  controls: [
    { type: "choice", id: "kind", label: "How they spread", value: "rho", options: [["rho", "Different speeds"], ["sym", "Equal speeds, each drags the other"], ["skew", "Equal speeds, opposite drag"]] },
    { id: "rho", label: "How much faster the second one spreads", min: 1, max: 8, step: 0.05, value: 4, fmt: (v) => `${v.toFixed(2)}×`, act: (s) => { s.set("kind", "rho"); } },
    { type: "button", label: "Stir it all up", act: (s) => { s.u.fill(0); s.v.fill(0); specks(s, 0.5); } },
  ],
  drag(s, g) { const x = Math.floor((s.pointer.x / g.w) * s.nx), y = Math.floor((s.pointer.y / s.H) * s.ny); if (y >= s.ny) return; for (let j = -3; j <= 3; j++) for (let i = -3; i <= 3; i++) if (i * i + j * j < 10) s.u[((y + j + s.ny) % s.ny) * s.nx + ((x + i + s.nx) % s.nx)] = 0.8; },
  down(s, g) { this.drag(s, g); },
  draw(g, s) {
    const { w, h, ctx } = g, foot = Math.max(120, h * 0.3), H = (s.H = h - foot), nx = Math.round(w / (w < 420 ? 3.2 : 4.4)), ny = Math.round((nx * H) / w); if (s.nx !== nx || s.ny !== ny) grid(s, nx, ny);
    specks(s, 0.003); step(s, still() ? 900 : 12);
    if (!s.shot) { s.shot = document.createElement("canvas"); s.shot.width = nx; s.shot.height = ny; s.im = new ImageData(nx, ny); s.hot = g.phaseRGB(0); s.cool = g.phaseRGB(0.5); }
    const d = s.im.data; let sum = 0; for (let i = 0; i < s.u.length; i++) { const a = s.u[i], c = a > 0 ? s.hot : s.cool, k = Math.min(1, Math.abs(a) * 2.6), e = k * k * 60; sum += a * a; d[4 * i] = c[0] + e; d[4 * i + 1] = c[1] + e; d[4 * i + 2] = c[2] + e; d[4 * i + 3] = 255 * k; } s.rms = Math.sqrt(sum / s.u.length);
    s.shot.getContext("2d").putImageData(s.im, 0, 0); ctx.imageSmoothingEnabled = true; ctx.imageSmoothingQuality = "high"; ctx.drawImage(s.shot, 0, 0, w, H);
    const D = spread(s), f = g.frame(16, H + 14, w - 32, foot - 46, [0, 2.4], [-0.72, 0.34]), z = f.Y(0), b = (s.band = band(D)); g.line([[0, H], [w, H]], g.faint, 1);
    if (b) { const hi = Math.min(2.4, b[1]), pts = [[f.X(b[0]), z]]; for (let i = 0; i <= 60; i++) { const q = b[0] + ((hi - b[0]) * i) / 60; pts.push([f.X(q), f.Y(Math.max(0, growth(q, D)))]); } g.fill([...pts, [f.X(hi), z]], g.phase(0, 0.5)); }
    g.line([[0, z], [w, z]], "rgba(243,236,223,.5)", 1); ctx.save(); ctx.beginPath(); ctx.rect(0, H, w, foot - 30); ctx.clip(); g.plot(f, (q) => growth(q, D), 0, 2.4, g.ink, 2.2, 480); ctx.restore(); g.text("grows", w - 14, z - 8, { align: "right", size: 13, color: g.phase(0) }); g.text("fades", w - 14, z + 18, { align: "right", size: 13 });
    g.text("Broad ripples", 14, h - 10, { size: 13 }); g.text("Fine ripples \u2192", w - 14, h - 10, { size: 13, align: "right" });
  },
  read: (s) => [["Tipping point", s.kind === "rho" ? `${CRITICAL.toFixed(4)}×` : "none needed"], ["Ripples that grow", s.band ? `q from ${s.band[0].toFixed(3)} to ${s.band[1].toFixed(3)}` : "none", s.band ? "moves" : "still"]],
  say: (s) => s.kind !== "rho" ? "Both spread at the same speed, yet each one's flow pushes on the other. That alone is enough for a band of ripples to grow into a pattern." : s.band ? `Spreading is making the pattern: the second substance spreads ${s.rho.toFixed(2)} times faster, past the tipping point of 3.32, so ripples in the orange band grow instead of fading.` : `At ${s.rho.toFixed(2)} times faster, below the tipping point of 3.32, every ripple fades and the dish goes blank. Drag on it: your marks dissolve.`,
};
