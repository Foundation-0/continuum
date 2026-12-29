// Guess an energy E and the average of x² for H = p² + μx² + gx⁴. Every higher average then follows. The average of a
// squared polynomial cannot be negative, so each guess dies at the first power where a square would be negative.
import { glide, still } from "./_g4.js";
export function moments(E, m2, mu, g, K) { // m[s] is the average of x^(2s)
  const m = [1, m2]; for (let s = 2; s <= K; s++) { const t = 2 * s - 3; m[s] = (4 * t * E * m[s - 2] + (t > 1 ? t * (t - 1) * (t - 2) * m[s - 3] : 0) - 4 * (t + 1) * mu * m[s - 1]) / (4 * (t + 2) * g); } return m;
}
export const DEEP = 12, NEVER = 99;
const A = new Float64Array(49), MO = new Float64Array(DEEP + 1);
export function firstFail(E, m2, mu, g, deep = DEEP) { // power at which the guess is ruled out, or NEVER
  const m = MO; m[0] = 1; m[1] = m2; for (let s = 2; s <= deep; s++) { const t = 2 * s - 3; m[s] = (4 * t * E * m[s - 2] + (t > 1 ? t * (t - 1) * (t - 2) * m[s - 3] : 0) - 4 * (t + 1) * mu * m[s - 1]) / (4 * (t + 2) * g); }
  let fail = NEVER;
  for (let odd = 0; odd < 2; odd++) { const n = Math.floor((deep - odd) / 2) + 1; // even and odd powers separate
    for (let i = 0; i < n; i++) for (let j = 0; j <= i; j++) A[i * 7 + j] = m[i + j + odd];
    for (let k = 0; k < n; k++) { const p = A[k * 7 + k]; if (!(p > 0)) { fail = Math.min(fail, 2 * k + odd); break; } for (let i = k + 1; i < n; i++) { const f = A[i * 7 + k] / p; for (let j = k + 1; j <= i; j++) A[i * 7 + j] -= f * A[j * 7 + k]; } } }
  return fail;
}
export const CASES = { bowl: { mu: 1, g: 1, view: [0, 2.2, 0, 0.7], home: [1.3922885, 0.3057971], near: [1.3913, 1.3933, 0.3055, 0.3061] }, wells: { mu: -2, g: 1, view: [-0.8, 2.6, 0, 1.75], home: [0.1378, 0.604], near: [0.05, 0.23, 0.56, 0.65] } };
const windowOf = (s) => { const c = CASES[s.which], z = s.zoom, k = (i) => { const a = c.view[i], b = c.near[i], u = (0.02 ** z - 0.02) / 0.98; return b + (a - b) * u; }; return [k(0), k(1), k(2), k(3)]; };
function scan(s, g) {
  const key = [s.which, s.zoom, g.w, g.h].join(); if (s.key === key) return; s.key = key;
  const nx = (s.nx = Math.round(g.w / 2.2)), ny = (s.ny = Math.round(g.h / 2.2)), c = CASES[s.which], [a, b, lo, hi] = (s.win = windowOf(s)); s.map = new Uint8Array(nx * ny);
  for (let j = 0; j < ny; j++) for (let i = 0; i < nx; i++) s.map[j * nx + i] = firstFail(a + ((b - a) * (i + 0.5)) / nx, hi - ((hi - lo) * (j + 0.5)) / ny, c.mu, c.g); s.shot = null; s.old = null;
}
function render(s) { // terraces: the later a guess dies, the lighter its ground
  const { nx, ny, map, K } = s, im = new ImageData(nx, ny); s.alive = 0;
  for (let j = 0; j < ny; j++) for (let i = 0; i < nx; i++) { const o = j * nx + i, d = Math.min(map[o], K + 1), edge = (i && Math.min(map[o - 1], K + 1) !== d) || (j && Math.min(map[o - nx], K + 1) !== d), q = 4 * o; let r, g, b, a;
    if (d > K) { s.alive++; r = 255; g = 158; b = 56; a = edge ? 255 : 205; } else { const v = d < 3 ? 0.02 : 0.1 + 0.045 * d; r = 168; g = 156; b = 214; a = 255 * (edge ? Math.min(0.9, v + 0.38) : v); }
    im.data[q] = r; im.data[q + 1] = g; im.data[q + 2] = b; im.data[q + 3] = a; }
  if (s.shot) { s.old = s.shot; s.fade = 1; } s.shot = document.createElement("canvas"); s.shot.width = nx; s.shot.height = ny; s.shot.getContext("2d").putImageData(im, 0, 0); s.shown = K;
}
const pick = (s, g) => { const [a, b, lo, hi] = s.win; s.guess = [a + ((b - a) * s.pointer.x) / g.w, hi - ((hi - lo) * s.pointer.y) / g.h]; };

export default {
  live: true, touch: "pan-y",
  controls: [
    { id: "K", label: "Highest power tested", min: 2, max: 12, step: 1, value: 3, act: (s) => { s.tide = null; } },
    { id: "zoom", label: "Zoom to the island", min: 0, max: 1, step: 0.01, value: 0, fmt: (v) => (v ? `${Math.round(100 * v)}%` : "whole map") },
    { type: "choice", id: "which", label: "Landscape", value: "bowl", options: [["bowl", "One bowl"], ["wells", "Two bowls"]], act: (s) => { s.set("zoom", 0); s.guess = CASES[s.which].home.map((v, i) => v * (i ? 1.2 : 0.7)); } },
    { type: "button", label: "Raise the tide", act: (s) => { s.tide = 0; s.top = 12; s.set("K", 2); s.set("zoom", 0); } },
  ],
  init(s) { s.guess = [1.0, 0.27]; s.tide = 0; s.top = 6; },
  down: pick, drag: pick,
  draw(g, s) {
    if (s.tide != null) { s.tide += still() ? 99 : g.dt * 1.1; const k = Math.min(s.top, 2 + Math.floor(s.tide)); if (k !== s.K) glide(s, "K", k); if (k === s.top) s.tide = null; }
    const { w, h, ctx } = g; scan(s, g); if (!s.shot || s.shown !== s.K) render(s);
    ctx.imageSmoothingEnabled = true; ctx.drawImage(s.shot, 0, 0, w, h); if (s.old && s.fade > 0) { s.fade -= g.dt * 1.8; ctx.globalAlpha = g.clamp(s.fade) * 0.85; ctx.drawImage(s.old, 0, 0, w, h); ctx.globalAlpha = 1; }
    const [a, b, lo, hi] = s.win, X = (e) => ((e - a) / (b - a)) * w, Y = (m) => ((hi - m) / (hi - lo)) * h, c = CASES[s.which];
    if (s.K > 7) { const list = s.which === "bowl" ? [c.home] : s.K > 10 ? [c.home, [1.713, 1.2172]] : []; for (const [e, m] of list) { const r = 15 + 60 * s.zoom; if (s.zoom < 0.55) { g.glow(X(e), Y(m), r + 18, 0, 0.5 + 0.2 * Math.sin(g.t * 3)); g.ring(X(e), Y(m), 13, g.ink, 1.3); } } }
    const step = (r) => { const p = 10 ** Math.floor(Math.log10(r / 3)), q = r / 3 / p; return p * (q > 5 ? 5 : q > 2 ? 2 : 1); }, de = step((b - a) * (w < 420 ? 1.5 : 1)), dm = step(hi - lo), pl = (v) => Math.max(0, -Math.floor(Math.log10(v) + 1e-9));
    for (let e = Math.ceil(a / de + 0.4) * de; X(e) < w - 84; e += de) { g.line([[X(e), h - 22], [X(e), h - 16]], g.dim, 1); g.text(e.toFixed(pl(de)), X(e), h - 5, { size: 13, align: "center", mono: true }); }
    for (let m = Math.ceil(lo / dm + 0.5) * dm; Y(m) > 40; m += dm) { if (Y(m) > h - 46) continue; g.line([[0, Y(m)], [6, Y(m)]], g.dim, 1); g.text(m.toFixed(pl(dm)), 10, Y(m) + 4, { size: 13, mono: true }); }
    g.text("Energy \u2192", w - 10, h - 26, { align: "right", color: g.ink }); g.text("\u2191 Average of x\u00b2", 10, 20, { color: g.ink });
    const [ge, gm] = s.guess, x = X(ge), y = Y(gm); s.fail = firstFail(ge, gm, c.mu, c.g); if (x > 0 && x < w && y > 0 && y < h) { const out = s.fail <= s.K; g.line([[x - 15, y], [x - 5, y]], g.ink); g.line([[x + 5, y], [x + 15, y]], g.ink); g.line([[x, y - 15], [x, y - 5]], g.ink); g.line([[x, y + 5], [x, y + 15]], g.ink);
      const right = x > w * 0.62; g.text(out ? "ruled out" : "still possible", x + (right ? -20 : 20), y - 8, { align: right ? "right" : "left", color: g.ink, size: 15 }); }
  },
  read: (s) => [["Your guess", `E ${s.guess[0].toFixed(3)}, x\u00b2 ${s.guess[1].toFixed(3)}`], ["It falls at power", s.fail > 12 ? "not by 12" : s.fail, s.fail > s.K ? "moves" : "wrong"], ["Map still possible", s.alive / s.map.length < 1e-4 ? "too small to draw" : `${((100 * s.alive) / s.map.length).toFixed(2)}%`]],
  say: (s) => s.zoom > 0.6 && s.K > 9 ? "Up close, the surviving guesses form a tiny island. The true energy is somewhere on it, found without ever solving for the wave." : s.fail <= s.K ? `Your guess would make the average of a square negative once powers up to ${s.fail} are tested, so no such particle exists. ${s.K < 12 ? "Test higher powers and the gold land shrinks." : "Only islands are left. Zoom in."}` : `Your guess is still possible. ${s.K < 12 ? "Test higher powers and see if it survives." : "Zoom in to see how small the island is."}`,
};
