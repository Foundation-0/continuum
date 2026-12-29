// A tiny network paints a picture: out = W₂·max(0, W₁·(x, y, 1)), out's direction is the colour.
// Each hidden wire i has a dial s: row i of W₁ is multiplied by s, column i of W₂ by 1/s.
// For s > 0 the output is identical; for s < 0 the keep-the-positives step reacts and it breaks.
import { again, ease, rng, TAU } from "./_g1.js";
export const W1 = [[2.2, 0.7, 0.1], [-1.5, 1.9, 0.35], [-0.6, -2.3, 0.2], [1.1, -1.7, 0.75], [-2.4, 0.2, -0.3], [0.5, 2.1, -0.85]], W2 = [[1.24, -0.36, -1.3, -0.61, 1.48, -1.35], [0.84, -1.46, 0.75, -1.37, -0.26, 0.66]];
export function net(x, y, s, balance = true) { let u = 0.25, v = -0.2; for (let i = 0; i < 6; i++) { const r = W1[i], a = (r[0] * s[i]) * x + (r[1] * s[i]) * y + r[2] * s[i]; if (a > 0) { const k = balance ? 1 / s[i] : 1; u += W2[0][i] * k * a; v += W2[1][i] * k * a; } } return [u, v]; }
export function drift(s, balance = true) { let m = 0; for (let i = 0; i <= 24; i++) for (let j = 0; j <= 16; j++) { const x = i / 8 - 1.5, y = j / 8 - 1, a = net(x, y, ONE), b = net(x, y, s, balance); m = Math.max(m, Math.hypot(a[0] - b[0], a[1] - b[1])); } return m; }
export const ONE = [1, 1, 1, 1, 1, 1];
const LIM = 3, safe = (v) => (Math.abs(v) < 0.2 ? (v < 0 ? -0.2 : 0.2) : v), LUT = [];
function paint(s, g, pic, dials, W, H) {
  if (!LUT.length) for (let i = 0; i < 512; i++) LUT.push(g.phaseRGB(i / 512));
  const c = (pic.c ??= document.createElement("canvas")); if (c.width !== W || c.height !== H) { c.width = W; c.height = H; pic.img = null; } const x = c.getContext("2d"), img = (pic.img ??= x.createImageData(W, H)), d = img.data, asp = W / H, a = dials.map((q, i) => W1[i][0] * q), out = dials.map((q) => (s.balance ? 1 / q : 1)), row = new Float64Array(6);
  for (let j = 0, k = 0; j < H; j++) { const y = 1 - (2 * (j + 0.5)) / H; for (let i = 0; i < 6; i++) row[i] = W1[i][1] * dials[i] * y + W1[i][2] * dials[i]; for (let i = 0; i < W; i++, k += 4) { // same sum as net(), one row at a time
    const x = ((i + 0.5) / W - 0.5) * 2 * asp; let u = 0.25, v = -0.2; for (let m = 0; m < 6; m++) { const z = a[m] * x + row[m]; if (z > 0) { u += W2[0][m] * out[m] * z; v += W2[1][m] * out[m] * z; } }
    const r = Math.sqrt(u * u + v * v), f = r * 1.6 - Math.floor(r * 1.6), b = (0.28 + 0.72 * Math.min(1, r / 2.2)) * (0.35 + 0.65 * Math.min(1, Math.min(f, 1 - f) * 14)) * (0.74 + 0.26 * f), q = LUT[((Math.atan2(v, u) / TAU + 1) * 512) & 511]; d[k] = q[0] * b; d[k + 1] = q[1] * b; d[k + 2] = q[2] * b; d[k + 3] = 255; } }
  x.putImageData(img, 0, 0); return c;
}
const all = (f) => (s) => { s.goal = s.goal.map(f); };

export default {
  touch: "none",
  controls: [
    { type: "button", label: "Shuffle the insides", act: (s) => { s.goal = s.goal.map(() => +(0.3 * 10 ** (Math.random() * 0.98)).toFixed(2)); } }, { type: "button", label: "One wrong sign", act: (s) => { s.goal = s.goal.map((v, i) => (i === 2 ? -1 : Math.abs(v))); } }, { type: "button", label: "Put it back", act: (s) => { s.goal = [...ONE]; } },
    { id: "balance", type: "toggle", label: "Balance the outgoing wire", value: true },
  ],
  init(s) { s.goal = [2.4, 0.5, 1.4, 0.8, 2.9, 0.4]; s.dial = [...s.goal]; s.pic = {}; s.ref = {}; },
  draw(g, s) {
    const { w, h } = g, ph = Math.round(h * 0.56), cell = w > 560 ? 1.25 : 1, W = Math.round(w / cell), H = Math.round(ph / cell); let busy = false;
    s.dial = s.dial.map((v, i) => { const x = ease(v, s.goal[i], g.dt, 6); if (x !== s.goal[i]) busy = true; return x; }); if (busy) again(s);
    const use = (s.use = s.dial.map(safe)), key = `${use}|${s.balance}|${W}|${H}`; if (key !== s.key) { s.img = paint(s, g, s.pic, use, W, H); s.key = key; s.off = drift(use, s.balance); }
    const c = g.ctx; c.save(); c.beginPath(); c.roundRect(0, 0, w, ph, 10); c.clip(); c.imageSmoothingEnabled = true; c.drawImage(s.img, 0, 0, w, ph); c.restore(); const broken = s.off > 1e-9;
    if (broken) { const iw = Math.min(150, w * 0.32), ih = (iw * ph) / w; const b = s.balance; s.balance = true; if (s.refKey !== `${W}${H}`) { s.refImg = paint(s, g, s.ref, ONE, W, H); s.refKey = `${W}${H}`; } s.balance = b; c.drawImage(s.refImg, w - iw - 12, 12, iw, ih); c.strokeStyle = g.ink; c.lineWidth = 1.5; c.strokeRect(w - iw - 12, 12, iw, ih); c.fillStyle = "rgba(10,9,17,.75)"; c.fillRect(w - iw - 12, 12 + ih, iw, 22); g.text("before", w - iw / 2 - 12, 28 + ih, { size: 14, color: g.ink, align: "center" }); }
    // six wires: thickness below the dial is the inner number, above it the outer one
    const y0 = ph + 18, y1 = h - 42, Y = (v) => y0 + ((LIM - v) / (2 * LIM)) * (y1 - y0), gap = w / 6; s.geo = [gap, y0, y1];
    g.dash([0, Y(0)], [w, Y(0)], "rgba(243,236,223,.4)", 1); 
    use.forEach((v, i) => { const x = gap * (i + 0.5), y = Y(s.dial[i]), bad = v < 0, th = (q) => g.clamp(3.2 * q, 0.8, 15), col = bad ? g.phase(0.25) : "rgba(243,236,223,.85)", out = s.balance ? 1 / Math.abs(v) : 1;
      g.line([[x, h - 28], [x, y]], bad ? g.phase(0.25, 0.7) : "rgba(243,236,223,.55)", th(Math.abs(v))); g.line([[x, y], [x, ph + 2]], bad ? g.phase(0.25, 0.7) : "rgba(243,236,223,.55)", th(out));
      g.dot(x, y, 12, g.ground); g.ring(x, y, 12, col, 2.5); g.dot(x, y, 4, col); g.text(`×${v.toFixed(1).replace("-", "−")}`, x, h - 7, { size: 13, mono: true, align: "center", color: bad ? g.phase(0.25) : g.ink }); });
    g.text("0", 4, Y(0) - 5, { size: 13 });
  },
  down(s, g) { const [gap, y0] = s.geo || []; s.hold = gap && s.pointer.y > y0 - 14 ? Math.min(5, Math.max(0, Math.floor(s.pointer.x / gap))) : -1; if (s.hold >= 0) set(s); },
  drag(s) { if (s.hold >= 0) set(s); }, up: (s) => { s.hold = -1; },
  read: (s) => [["Inner wires changed", `${s.use.filter((v) => Math.abs(v - 1) > 1e-3).length} of 6`], ["Largest change in the picture", s.off < 1e-9 ? "0" : s.off.toFixed(2), s.off < 1e-9 ? "still" : "wrong"]],
  say(s) { const bad = s.use.findIndex((v) => v < 0), n = s.use.filter((v) => Math.abs(v - 1) > 1e-3).length; if (bad >= 0) return `Dial ${bad + 1} went below zero. The network keeps only positive signals, so a flipped sign lets the wrong ones through and the picture breaks.`; if (!s.balance && n) return "The inner wires were scaled and the outgoing ones were not adjusted to match, so the picture changes."; return n ? `This network paints the picture above. ${n === 1 ? "One of its inner wires has" : `${n === 6 ? "All six" : `${n} of the six`} inner wires have`} been rescaled, each balanced on the way out, and the picture is exactly the same. Drag a dial below zero.` : "This network paints the picture above. Drag any dial and try to change the picture."; },
};
function set(s) { const [, y0, y1] = s.geo, v = LIM - ((s.pointer.y - y0) / (y1 - y0)) * 2 * LIM; s.goal[s.hold] = s.dial[s.hold] = Math.min(LIM, Math.max(-LIM, v)); }
