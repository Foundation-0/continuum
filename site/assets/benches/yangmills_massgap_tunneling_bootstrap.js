// H = p² + x²y² on a plane. The two lowest waves are solved in a basis of Hermite functions, then mixed.
// The dots are carried by the exact flow of that mixed wave, so their beat is the energy gap. Colour is the wave's phase.
const M = 16;
function oneD(parity, n) { // x² and p² between Hermite functions of one parity
  const X = [], P = []; for (let i = 0; i < n; i++) { X[i] = Array(n).fill(0); P[i] = Array(n).fill(0); const k = 2 * i + parity; X[i][i] = P[i][i] = k + 0.5; if (i) { const r = Math.sqrt((k - 1) * k) / 2; X[i][i - 1] = X[i - 1][i] = r; P[i][i - 1] = P[i - 1][i] = -r; } } return { X, P };
}
export function level(px, py, n = M) { // lowest level with the given parity in x and y: inverse iteration on a dense Cholesky factor
  const a = oneD(px, n), b = oneD(py, n), N = n * n, A = new Float64Array(N * N);
  for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) for (let k = Math.max(0, i - 1); k <= Math.min(n - 1, i + 1); k++) for (let l = Math.max(0, j - 1); l <= Math.min(n - 1, j + 1); l++) A[(i * n + j) * N + k * n + l] = a.X[i][k] * b.X[j][l] + (j === l ? a.P[i][k] : 0) + (i === k ? b.P[j][l] : 0);
  for (let j = 0; j < N; j++) { for (let k = Math.max(0, j - n - 1); k < j; k++) { const v = A[j * N + k]; if (v) for (let i = j; i < Math.min(N, j + n + 2); i++) A[i * N + j] -= A[i * N + k] * v; } const d = Math.sqrt(A[j * N + j]); for (let i = j; i < Math.min(N, j + n + 2); i++) A[i * N + j] /= d; }
  let v = Float64Array.from({ length: N }, (_, i) => 1 / (1 + i)), E = 0;
  for (let it = 0; it < 40; it++) {
    const x = v.slice(); for (let i = 0; i < N; i++) { for (let k = Math.max(0, i - n - 1); k < i; k++) x[i] -= A[i * N + k] * x[k]; x[i] /= A[i * N + i]; }
    for (let i = N - 1; i >= 0; i--) { for (let k = i + 1; k < Math.min(N, i + n + 2); k++) x[i] -= A[k * N + i] * x[k]; x[i] /= A[i * N + i]; }
    const r = Math.hypot(...x); E = v.reduce((t, q, i) => t + q * x[i], 0); v = x.map((q) => q / r); E = 1 / (E || 1);
  }
  return { E, v, px, py, n };
}
export const BOX = 5.2, G = 105;
function paint({ v, px, py, n }) { // the wave on a grid
  const herm = (x) => { const h = [Math.PI ** -0.25 * Math.exp((-x * x) / 2)]; h[1] = Math.SQRT2 * x * h[0]; for (let k = 2; k < 2 * n + 2; k++) h[k] = Math.sqrt(2 / k) * x * h[k - 1] - Math.sqrt((k - 1) / k) * h[k - 2]; return h; };
  const H = Array.from({ length: G }, (_, i) => herm(-BOX + (2 * BOX * i) / (G - 1))), F = new Float64Array(G * G);
  for (let i = 0; i < n; i++) for (let y = 0; y < G; y++) { let c = 0; for (let j = 0; j < n; j++) c += v[i * n + j] * H[y][2 * j + py]; for (let x = 0; x < G; x++) F[y * G + x] += c * H[x][2 * i + px]; }
  return F;
}
const COUNT = 1500, SPEED = 1.1;
const kick = (s, ang) => { const k = Math.sqrt(2.38); s.ball = { x: 0, y: 0, p: k * Math.cos(ang), q: k * Math.sin(ang), trail: [], gone: 0, ang }; };
const scatter = (s) => { s.phi = 0; const m = s.mix, c = Math.sqrt(1 - m); let top = 0; const rho = s.a.map((f, i) => { const r = (c * f + Math.sqrt(m) * s.b[i]) ** 2; top = Math.max(top, r); return r; }); s.dots = []; while (s.dots.length < COUNT) { const i = Math.floor(Math.random() * G * G); if (Math.random() * top < rho[i]) s.dots.push([-BOX + (2 * BOX * ((i % G) + Math.random() - 0.5)) / (G - 1), -BOX + (2 * BOX * (Math.floor(i / G) + Math.random() - 0.5)) / (G - 1)]); } };

export default {
  live: true,
  controls: [
    { id: "mix", label: "Share of the second energy level", min: 0, max: 0.5, step: 0.01, value: 0.5, fmt: (v) => `${Math.round(v * 100)}%`, act: scatter },
    { type: "button", label: "Roll a ball straight down a valley", act: (s) => kick(s, 0) }, { type: "button", label: "Roll it askew", act: (s) => kick(s, 0.4) },
  ],
  init(s) { s.one = level(0, 0); s.two = level(1, 0); s.a = paint(s.one); s.b = paint(s.two); s.gap = s.two.E - s.one.E; s.yaw = 0.5; s.pitch = 0.95; scatter(s); kick(s, 0.4); },
  drag(s, g, dx, dy) { s.yaw += dx * 0.008; s.pitch = g.clamp(s.pitch + dy * 0.006, 0.35, 1.5); },
  draw(g, s) {
    const { w, h } = g, P = g.view3(w / 2, h * 0.53, Math.min(w * 0.125, h * 0.135), s.yaw, s.pitch, 26), up = (z) => Math.min(z, 7) * 0.3, dt = g.dt * SPEED, L = 4.6;
    for (const c of [0.35, 0.7, 1.05, 1.4, 1.75, 2.1, 2.45]) for (const [sx, sy] of [[1, 1], [1, -1], [-1, 1], [-1, -1]]) { const pts = [], lo = c / L; for (let i = 0; i <= 40; i++) { const x = lo * (L / lo) ** (i / 40); pts.push(P([sx * x, up(c * c), (sy * c) / x])); } g.line(pts, `rgba(200,190,215,${0.44 - c * 0.12})`, 1); }
    g.line([P([-L - 0.4, 0, 0]), P([L + 0.4, 0, 0])], g.faint, 1); g.line([P([0, 0, -L - 0.4]), P([0, 0, L + 0.4])], g.faint, 1);
    // carry the dots: velocity 2·Im(∇ψ/ψ) for H = p² + V, phase difference phi = gap·t
    s.phi = (s.phi + s.gap * dt) % (2 * Math.PI); const ca = Math.sqrt(1 - s.mix), cb = Math.sqrt(s.mix), C = Math.cos(s.phi), S = Math.sin(s.phi), k = (G - 1) / (2 * BOX);
    const spin = (s.spin = ((s.spin || 0) + (s.one.E * dt) / (2 * Math.PI)) % 1), { a, b } = s;
    g.ctx.save(); g.ctx.globalCompositeOperation = "lighter";
    const put = Array.from({ length: 48 }, () => []);
    for (const d of s.dots) {
      let u = (d[0] + BOX) * k, v = (d[1] + BOX) * k; if (!(u > 1 && v > 1 && u < G - 3 && v < G - 3)) { const m = s.dots[Math.floor(Math.random() * COUNT)]; d[0] = m[0]; d[1] = m[1]; continue; }
      const i = u | 0, j = v | 0; u -= i; v -= j; const o = j * G + i, at = (F, q) => (F[q] * (1 - u) + F[q + 1] * u) * (1 - v) + (F[q + G] * (1 - u) + F[q + G + 1] * u) * v;
      const f = ca * at(a, o), e = cb * at(b, o), re = f + e * C, im = -e * S, rho = re * re + im * im + 1e-9;
      if (S && e) { const fx = (ca * (at(a, o + 1) - at(a, o - 1)) * k) / 2, ex = (cb * (at(b, o + 1) - at(b, o - 1)) * k) / 2, fy = (ca * (at(a, o + G) - at(a, o - G)) * k) / 2, ey = (cb * (at(b, o + G) - at(b, o - G)) * k) / 2;
        d[0] += g.clamp((2 * S * (e * fx - f * ex)) / rho, -9, 9) * dt; d[1] += g.clamp((2 * S * (e * fy - f * ey)) / rho, -9, 9) * dt; }
      const [x, y] = P([d[0], up((d[0] * d[1]) ** 2), d[1]]), hue = Math.atan2(im, re) / (2 * Math.PI) - spin; put[((Math.round(hue * 48) % 48) + 48) % 48].push(x, y);
    }
    put.forEach((q, c) => { for (const [r, a] of [[3, 0.2], [0.9, 0.95]]) { g.ctx.fillStyle = g.phase(c / 48, a); for (let i = 0; i < q.length; i += 2) g.ctx.fillRect(q[i] - r, q[i + 1] - r, 2 * r, 2 * r); } });
    g.ctx.restore();
    const o = s.ball; if (o) { for (let i = 0; i < 8; i++) { const q = dt / 8; o.p -= o.x * o.y * o.y * q; o.q -= o.y * o.x * o.x * q; o.x += 2 * o.p * q; o.y += 2 * o.q * q; o.p -= o.x * o.y * o.y * q; o.q -= o.y * o.x * o.x * q; }
      if (o.ang || Math.abs(o.x) < L + 1.5) { o.trail.push([o.x, up((o.x * o.y) ** 2), o.y]); if (o.trail.length > 420) o.trail.shift(); } else o.gone += g.dt;
      if (o.trail.length > 1) g.line(o.trail.map(P), "rgba(243,236,223,.55)", 1.2); if (!o.gone) { const [x, y] = P([o.x, up((o.x * o.y) ** 2), o.y]); g.dot(x, y, 6, g.ink); } else { const [x, y] = P([L + 0.9, 0, 0]); g.text("gone", x, y, { color: g.ink, align: "center" }); } }
    g.text("Coloured dots: the quantum wave and its phase", 12, 22, { color: g.ink, size: w < 400 ? 13 : 14 }); g.text("White ball: ordinary motion", 12, 42, { size: w < 400 ? 13 : 14 });
  },
  read: (s) => [["Lowest energy", s.one.E.toFixed(4)], ["Next energy", s.two.E.toFixed(4)], ["Gap", s.gap.toFixed(4), "moves"], ["One beat", s.mix ? `${((2 * Math.PI) / s.gap).toFixed(2)} time units` : "no beat"]],
  say: (s) => `${s.mix ? "The wave sloshes between the valleys, and the size of the energy gap sets how fast it beats." : "With only the lowest energy the wave stands still, held in the middle although the valleys never close."} ${s.ball.gone ? "The ball went exactly along a valley floor and never comes back. The wave cannot do that." : s.ball.ang ? "The ball, set off askew, rattles between narrowing walls and is thrown back." : "The ball rolls exactly along the valley floor."}`,
};
