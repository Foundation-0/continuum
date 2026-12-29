// The landscape M = x⁴y² + x²y⁴ − 3x²y² + 1. It never dips below zero yet is no sum of squares;
// multiplied by x² + y² it splits exactly into three squares, whose shares tint the surface.
import { sheet, camera, pace, normals, still, label } from "./_g3.js";
import { phaseRGB } from "../color.js";

export const M = (x, y) => x ** 4 * y ** 2 + x ** 2 * y ** 4 - 3 * x ** 2 * y ** 2 + 1;
export const squares = (x, y) => [(x * y * (x * x + y * y - 2)) ** 2, (y * (x * x - 1)) ** 2, (x * (y * y - 1)) ** 2];
const HALF = 1.45, N = 72, pos = new Float32Array(3 * (N + 1) ** 2), tri = new Uint32Array(6 * N * N), HUES = [0, 0.28, 0.72], RGB = HUES.map(phaseRGB), tall = (v) => 0.46 * Math.log(1 + 1.6 * Math.max(0, v));
for (let i = 0, k = 0; i < N; i++) for (let j = 0; j < N; j++) { const a = i * (N + 1) + j, b = a + 1, c = a + N + 1; tri.set([a, b, c, b, c + 1, c], k); k += 6; }

export default {
  live: true,
  controls: [
    { type: "choice", id: "mode", label: "Landscape", value: "plain", options: [["plain", "The formula alone"], ["times", "Multiplied by x² + y²"]] },
    { id: "yaw", label: "Walk around it", min: -3.14, max: 3.14, step: 0.01, value: 0.4, fmt: (v) => `${Math.round((v * 180) / Math.PI)}°` },
    { type: "button", label: "Stand in a zero, (1, 1)", act: (s) => { s.at = [1, 1]; } },
  ],
  init(s) { s.at = [0.55, 1.25]; s.mix = 0; s.sh = sheet(); s.pace = pace(); s.n = new Float32Array(pos.length); s.P = new Float32Array(pos.length); s.Q = new Float32Array(pos.length); s.C = new Float32Array(pos.length); },
  down(s, g) { this.drag(s, g); },
  drag(s, g) { // the grid point drawn closest to the finger
    if (!s.cam) return; let b = 9e9, z = -9; const { cx, cy, R, k } = s.cam; for (let i = 0; i < s.P.length; i += 3) { const x = cx - R + s.P[i] / k, y = cy - R + s.P[i + 1] / k, d = Math.hypot(x - s.pointer.x, y - s.pointer.y); if (d < 9 ? s.P[i + 2] > z || b > 9 : d < b && b > 9) { b = d; z = s.P[i + 2]; s.at = [Math.round(pos[i] * 100) / 100, Math.round(-pos[i + 2] * 100) / 100]; } } },
  draw(g, s) {
    const { w, h } = g, want = s.mode === "times" ? 1 : 0, wide = w > 540; s.mix += (want - s.mix) * (still() ? 1 : Math.min(1, g.dt * 3)); if (Math.abs(want - s.mix) < 0.002) s.mix = want;
    if (s.done !== s.mix) { s.done = s.mix; const m = s.mix; let p = 0; for (let i = 0; i <= N; i++) for (let j = 0; j <= N; j++, p += 3) { const x = -HALF + (2 * HALF * i) / N, y = -HALF + (2 * HALF * j) / N, q = squares(x, y), T = q[0] + q[1] + q[2]; pos[p] = x; pos[p + 1] = tall(M(x, y) * (1 - m) + m * T); pos[p + 2] = -y; for (let c = 0; c < 3; c++) s.C[p + c] = T > 1e-12 ? q[c] / T : 1 / 3; } normals(pos, tri, s.n); }
    const R = Math.min(wide ? w * 0.42 : w * 0.5, h * 0.5), cx = wide ? w * 0.42 : w / 2, cy = wide ? h * 0.52 : h * 0.4, scale = R / 2.5, k = s.pace.k, S = s.sh.size(2 * R * k, 2 * R * k), cam = { yaw: s.yaw + (still() ? 0 : Math.sin(g.t * 0.35) * 0.12), pitch: 0.92, persp: 9 }; s.cam = { cx, cy, R, k };
    const low = 0.3; S.wipe(); const m = s.mix, C = s.C; s.pace.time(() => { camera(pos, s.n, { ...cam, cx: R * k, cy: R * k + low * scale * k, scale: scale * k }, s.P, s.Q);
    S.mesh(s.P, s.Q, null, tri, (nx, ny, nz, _, o, u, v, t, A, B, D) => { if (nz < 0) { nx = -nx; ny = -ny; nz = -nz; } const f = Math.max(0, -0.45 * nx + 0.72 * ny + 0.53 * nz), sp = f > 0.85 ? f ** 34 * 70 : 0, rim = (1 - nz) * (1 - nz) * (1 - nz), x = u * pos[3 * A] + v * pos[3 * B] + t * pos[3 * D], z = u * pos[3 * A + 2] + v * pos[3 * B + 2] + t * pos[3 * D + 2], y = u * pos[3 * A + 1] + v * pos[3 * B + 1] + t * pos[3 * D + 1];
      const thread = Math.max(0, 1 - Math.abs(y * 6 - Math.round(y * 6)) * 11 * Math.max(0.25, ny)) * 0.3, l = 0.12 + 0.66 * f + 0.25 * rim, a = u * C[3 * A] + v * C[3 * B] + t * C[3 * D], b = u * C[3 * A + 1] + v * C[3 * B + 1] + t * C[3 * D + 1], c = 1 - a - b;
      for (let i = 0; i < 3; i++) { const plain = [176, 168, 200][i], tint = a * RGB[0][i] + b * RGB[1][i] + c * RGB[2][i]; o[i] = (plain + m * (tint - plain)) * l + sp + 200 * thread; } o[3] = 255; });
    S.show(); }); g.ctx.drawImage(S.c, cx - R, cy - R, 2 * R, 2 * R);
    const V = g.view3(cx, cy + low * scale, scale, cam.yaw, cam.pitch, 9), H = (x, y) => tall(M(x, y) * (1 - m) + m * (x * x + y * y) * M(x, y)), zeros = [[1, 1], [1, -1], [-1, 1], [-1, -1]]; if (m > 0.5) zeros.push([0, 0]);
    for (const [x, y] of zeros) { const p = V([x, H(x, y) + 0.01, -y]), iz = Math.round((p[1] - cy + R) * k) * S.W + Math.round((p[0] - cx + R) * k); if (p[2] < S.z[iz] - 0.08) continue; g.glow(p[0], p[1], 17, 0.75, 0.9); g.dot(p[0], p[1], 2.5, g.ink); }
    const [x, y] = s.at, q = squares(x, y), T = q[0] + q[1] + q[2], val = M(x, y), foot = V([x, H(x, y), -y]), head = V([x, H(x, y) + 0.9, -y]); g.line([foot, head], g.ink, 1.5); g.dot(foot[0], foot[1], 4, g.ink); g.ring(foot[0], foot[1], 9, g.ink, 1.2);
    // The height under the pin, as a tower: one plain block, or three squares stacked.
    const bx = wide ? w * 0.84 : w * 0.5, W = wide ? 54 : w * 0.7, L = wide ? h * 0.56 : 26, top = Math.max(1.2, want ? T : val) * 1.05, unit = (wide ? L : W) / top, by = wide ? h * 0.8 : h - 50, parts = want ? q.map((v, i) => [v, HUES[i]]) : [[val, null]]; let c = 0;
    for (const [v, hue] of parts) { const z = v * unit; g.ctx.fillStyle = hue === null ? "rgba(176,168,200,.55)" : g.phase(hue, 0.8); if (wide) g.ctx.fillRect(bx - W / 2, by - c - z, W, Math.max(0, z - 1)); else g.ctx.fillRect(bx - W / 2 + c, by - L, Math.max(0, z - 1), L); if (z > 20 && hue !== null) label(g, v.toFixed(2), wide ? bx : bx - W / 2 + c + z / 2, wide ? by - c - z / 2 + 5 : by - L / 2 + 5, { size: 13, align: "center", color: g.ink }); c += z; }
    g.line(wide ? [[bx - W / 2 - 8, by], [bx + W / 2 + 8, by]] : [[bx - W / 2, by - L - 6], [bx - W / 2, by + 6]], g.ink, 1.5); const say = want ? `three squares: ${T.toFixed(3)}` : `height here: ${val.toFixed(3)}`; label(g, say, bx, by + 24, { size: 14, align: "center", color: g.ink });
  },
  read: (s) => { const [x, y] = s.at, q = squares(x, y), T = (x * x + y * y) * M(x, y), n = (v) => v.toFixed(2).replace("-", "−"); return [["Pin at", `${n(x)}, ${n(y)}`], [s.mode === "times" ? "Height" : "Height, never below 0", (s.mode === "times" ? T : M(x, y)).toFixed(4), "still"], s.mode === "times" ? ["Three squares add to", (q[0] + q[1] + q[2]).toFixed(4), "still"] : ["x²y² term needed", "−3; squares give 0 or more", "wrong"]]; },
  say: (s) => s.mode === "times" ? "Multiplied by x² + y², the same landscape is built from exactly three squares. Each colour is one square's share of the height. Drag the pin and watch them stack to the total." : Math.abs(M(...s.at)) < 1e-6 ? "Here the ground touches zero exactly. It does so at four places, and nowhere does it go below." : "This ground never goes below zero; it only touches it at the four lit pits. Yet no pile of squares can ever build it. Try multiplying it by x² + y².",
};
