// The twelve worlds. Each one says where every point goes, what the visitor
// can turn, and what the page reads back. Numbers come from math.js.
import { rng, gauss, aliasOf, PHI, eliminate, flow, cell600, e8, leech, shadow23, penrose, split5, visibility, slitIntensity, syncThreshold, TURING, growth, cliffPatch, survives, islandWindow } from "./math.js";

const TAU = 2 * Math.PI, pct = (x) => `${(100 * x).toFixed(1)}%`;

// Scratch arrays shared by all worlds: A and B are the ends of a point's path,
// C is (place on the path, speed along it, hue, size).
let A, B, C, perm;
function arrays(N) {
  if (A?.length === 4 * N) return;
  A = new Float32Array(4 * N); B = new Float32Array(4 * N); C = new Float32Array(4 * N); perm = new Uint32Array(N);
  const r = rng(7); for (let i = 0; i < N; i++) perm[i] = i; for (let i = N - 1; i > 0; i--) { const j = Math.floor(r() * (i + 1)); [perm[i], perm[j]] = [perm[j], perm[i]]; }
}
function place(S, fn, seed = 3) { // fn(k, r, put): put(a, b, u, speed, hue, size)
  arrays(S.N); const r = rng(seed);
  for (let i = 0; i < S.N; i++) {
    const o = 4 * perm[i];
    fn(i, r, (a, b, u, v, hue, size) => { for (let k = 0; k < 4; k++) { A[o + k] = a[k] || 0; B[o + k] = b ? b[k] || 0 : A[o + k]; } C[o] = u; C[o + 1] = v; C[o + 2] = hue; C[o + 3] = size; });
  }
  S.setTargets({ A, B: B, C });
}
// Points along the edges of a figure, plus a bright cluster at each corner.
function wire(S, V, E, { hue, corner = 0.16, blur = 0.004, size = 0.9, flow: speed = 0, dot = 1.7, dotBlur = 0.007 }) {
  place(S, (i, r, put) => {
    if (i < corner * S.N) { const k = i % V.length, v = V[k]; put(v.map((x) => x + gauss(r) * dotBlur), null, 0, 0, hue(k, k), dot * (0.6 + r())); }
    else { const [a, b] = E[i % E.length], j = [0, 0, 0, 0].map(() => gauss(r) * blur); put(V[a].map((x, n) => x + j[n]), V[b].map((x, n) => x + j[n]), r(), speed, hue(a, b), size * (0.6 + 0.6 * r())); }
  });
}
const look = (S, g) => Object.assign(S.goal, { yaw: 0, pitch: 0, xw: 0, yw: 0, zw: 0, cam: 3.2, zoom: 1, d4: 0 }, g);
// Bring an angle back within one turn so a world never unwinds a long spin.
const settleAngles = (S) => { for (const k of ["yaw", "pitch", "xw", "yw", "zw"]) { const t = Math.round(S.view[k] / TAU) * TAU; S.view[k] -= t; S.goal[k] -= t; } };

/* 0. Sand on a plate */
const MODES = [[1, 2], [2, 3], [1, 4], [3, 5], [2, 5], [4, 5], [3, 7], [5, 6]];
const plate = {
  id: "opening", hue: 0.66, live: true,
  controls: [{ type: "button", label: "Strike the plate", act: (s) => s.set("mode", (s.mode + 1) % MODES.length) }, { type: "slider", id: "shake", label: "How hard it shakes", min: 0, max: 2.5, step: 0.01, value: 1, fmt: (v) => v.toFixed(2) }],
  init(s) { s.mode = 1; },
  enter(S, s) { settleAngles(S); look(S, {}); S.world = { mode: 1, px: 1.35, gain: 1.5 }; place(S, (i, r, put) => put([0, 0, 0, 0], null, 0, 0, 0.6, 1)); this.change(S, s); },
  change(S, s) { const [m, n] = MODES[s.mode]; S.P = [m / 2, n / 2, 0.52 + s.mode * 0.055, s.shake]; },
  tick(S) { const [x, y] = S.unproject(S.gl.canvas.clientWidth, 0); S.Q = [Math.max(1, x) + 0.12, Math.max(0.8, y) + 0.12, 0, 0]; },
  tap(S, s) { s.set("mode", (s.mode + 1) % MODES.length); },
  read: (s) => [["Pattern", `${MODES[s.mode].join(" by ")}`]],
  say: () => "Every bright line is a place that is not moving. Tap to strike a new note.",
};

/* 1. The net */
const WAVES = [[1, 1, 0.5, 0], [3, -2, 0.28, 1], [7, 4, 0.26, 2]], ENOUGH = 15;
const net = {
  id: "net", hue: 0.5, live: true,
  controls: [{ id: "N", label: "Knots per side of the net", min: 5, max: 24, step: 1, value: 20 }, { id: "slide", label: "Slide the net", min: 0, max: 1, step: 0.01, value: 0, fmt: (v) => `${Math.round(v * 100)}%` }, { type: "toggle", id: "truth", label: "Show the real surface", value: false }],
  enter(S, s) { settleAngles(S); look(S, { yaw: 0.35, pitch: 0.98, cam: 3.4, zoom: 0.98 }); S.world = { mode: 3, px: 1.35, gain: 1 }; s.last = 0; this.change(S, s); },
  change(S, s) {
    // A knot at (j + δ)/N cannot tell k from k + mN; the impostor picks up a phase 2πmδ as the net slides.
    WAVES.forEach(([kx, ky, a, ph], i) => { const [x, y] = s.truth ? [kx, ky] : [aliasOf(kx, s.N), aliasOf(ky, s.N)], m = (kx - x) / s.N + (ky - y) / s.N; S.waves.set([x / 2, y / 2, a, ph + TAU * m * s.slide], 4 * i); });
    S.waves.fill(0, 12); S.Q = [0.34, 1, 0.42, 0];
    const key = `${s.N}/${s.slide}`; if (key === s.last) return; s.last = key;
    const R = 1.3, knots = []; for (let i = -2; i <= s.N * R * 2 + 2; i++) for (let j = -2; j <= s.N * R * 2 + 2; j++) { const x = ((i + s.slide) / s.N) * 2 - Math.ceil(R / 2) * 2 + 0, y = ((j + s.slide) / s.N) * 2 - Math.ceil(R / 2) * 2; if (Math.abs(x) <= R && Math.abs(y) <= R) knots.push([x, y]); }
    place(S, (i, r, put) => {
      if (i < S.N * 0.09) { const [x, y] = knots[i % knots.length], q = 0.011; put([x + gauss(r) * q, y + gauss(r) * q, 0, 0], null, 0, 1e-9, 0.08, 1.9); }
      else put([(r() * 2 - 1) * R, (r() * 2 - 1) * R, 0, 0], null, 0, 1e-9, 0.6, 0.95);
    });
    // mode 3 reads C.y as the height factor
    for (let i = 0; i < S.N; i++) C[4 * i + 1] = 1; S.setTargets({ C });
  },
  read: (s) => { const f = ([x, y]) => `(${aliasOf(x, s.N)}, ${aliasOf(y, s.N)})`; return [["Fastest true ripple", "(7, 4)"], ["What the net reports", f([7, 4]), s.N >= ENOUGH ? "still" : "wrong"], ["Knots needed", `${ENOUGH} or more`]]; },
  say: (s) => s.truth ? "This is the real surface. The knots sit on it exactly, as they sat on the false one." : s.N >= ENOUGH ? "The net is fine enough. The surface it reports is the real one, and sliding the net changes nothing." : s.slide > 0 ? "The false ripple shifts when you slide the net. That is how you catch it: a real thing would not care." : "Every knot is still correct, and the surface between them is an invention. Slide the net and watch it move.",
};

/* 2. The cone */
const NAMED = [["A", 0, 0], ["B", 0.35, 0.8], ["C", 0.85, 0.3], ["D", -0.8, -0.2]];
const boost = (rap, x, t) => [Math.cosh(rap) * x - Math.sinh(rap) * t, Math.cosh(rap) * t - Math.sinh(rap) * x];
const cone = {
  id: "order", hue: 0.42, live: false, labels: true, spin: 0.05,
  controls: [{ id: "v", label: "Your speed", min: -0.9, max: 0.9, step: 0.01, value: 0, fmt: (v) => `${Math.round(v * 100)}% of light` }],
  enter(S, s) {
    settleAngles(S); look(S, { yaw: 0.42, pitch: 0.24, cam: 4, zoom: 0.92 }); S.world = { mode: 4, px: 1.4, gain: 1.05 };
    place(S, (i, r, put) => {
      const f = i / S.N;
      if (f < 0.4) { const t = (r() * 2 - 1) * 3.2, a = r() * TAU, k = Math.abs(t); put([k * Math.cos(a), t, k * Math.sin(a), 0], null, 0, 0, 0.66, 0.62); }          // the cone itself
      else if (f < 0.62) { const w = r() * 3 - 1.5, a = r() * TAU, sg = r() < 0.5 ? 1 : -1, q = 0.55; put([q * Math.sinh(w) * Math.cos(a), sg * q * Math.cosh(w), q * Math.sinh(w) * Math.sin(a), 0], null, 0, 0, sg > 0 ? 0.04 : 0.22, 0.8); } // equal waiting time from A
      else { const x = (r() * 2 - 1) * 3.4, t = (r() * 2 - 1) * 3.4, z = (r() * 2 - 1) * 1.2, i2 = t * t - x * x - z * z; put([x, t, z, 0], null, 0, 0, i2 > 0 ? (t > 0 ? 0.04 : 0.22) : 0.5, 1); }
    }); this.change(S, s);
  },
  change(S, s) { s.rap = Math.atanh(s.v); S.P = [s.rap, 1.12, 0, 0]; },
  marks: (s) => NAMED.map(([n, x, t]) => { const [X, T] = boost(s.rap || 0, x, t); return { p: [X, T, 0, 0], text: n }; }),
  read: (s) => { const f = ([n, x, t]) => { const T = boost(s.rap || 0, x, t)[1]; return [`${n} happens`, `${Math.abs(T).toFixed(2)} ${T > 0 ? "after" : "before"} A`, n === "B" ? "still" : T * t < 0 ? "moves" : ""]; }; return [...NAMED.slice(1).map(f), ["A to B, squared interval", (0.8 ** 2 - 0.35 ** 2).toFixed(4), "still"]]; },
  say: (s) => Math.abs(s.v) < 0.02 ? "You are standing still. Move, and watch what happens to before and after." : boost(s.rap, 0.85, 0.3)[1] < 0 || boost(s.rap, -0.8, -0.2)[1] > 0 ? "An event outside the cone has swapped sides: it was after A, now it is before, or the reverse. B can never do that." : "Every event slides along its own curve. No event ever crosses the cone.",
};

/* 3. The cut */
const NODES = [[-1, 0.62, 0.1], [0.05, 1.05, -0.15], [1.05, 0.5, 0.2], [0.75, -0.82, -0.1], [-0.72, -0.86, 0.15], [-0.42, 0.42, 0.42], [0.38, 0.45, -0.35], [0.5, -0.2, 0.4], [-0.1, -0.4, -0.42], [-0.6, -0.12, -0.2], [0.02, 0.06, 0.12]];
const WIRES = [[0, 5, 2], [1, 5, 1], [1, 6, 2], [2, 6, 1], [2, 7, 3], [3, 7, 1], [3, 8, 2], [4, 8, 1], [4, 9, 2], [0, 9, 1], [5, 10, 2], [6, 10, 1], [7, 10, 2], [8, 10, 1], [9, 10, 3], [5, 6, 1], [6, 7, 1], [7, 8, 2], [8, 9, 1], [9, 5, 1]];
const START = flow(WIRES, 0, 3).R;
const cut = {
  id: "cut", hue: 0.1, live: true, labels: true, spin: 0.12,
  controls: [{ type: "button", label: "Remove a junction", act: (s) => { const k = [10, 8, 6, 5, 9, 7].find((n) => !s.gone.has(n)); if (k !== undefined) s.remove(k); } }, { type: "button", label: "Put them back", act: (s) => { s.gone = new Set(); s.net = WIRES; s.fresh = true; } }],
  init(s) { s.gone = new Set(); s.net = WIRES; s.fresh = true; s.remove = (k) => { s.gone.add(k); s.net = eliminate(s.net, k); s.fresh = true; s.redraw(); }; },
  enter(S, s) { settleAngles(S); look(S, { yaw: 0.2, pitch: -0.12, cam: 3.6, zoom: 0.86 }); S.world = { mode: 0, px: 1.5, gain: 1.15, rate: 1.7 }; s.fresh = true; this.change(S, s); },
  change(S, s) {
    if (!s.fresh) return; s.fresh = false; s.f = flow(s.net, 0, 3); const { V, currents, R } = s.f, live = NODES.map((_, i) => i).filter((i) => !s.gone.has(i));
    const weight = currents.map((c) => 0.25 + Math.sqrt(Math.abs(c)) * 2), total = weight.reduce((a, b) => a + b), cum = []; weight.reduce((a, w, i) => (cum[i] = a + w / total), 0);
    const hue = (v) => 0.02 + 0.5 * (1 - v / R);
    place(S, (i, r, put) => {
      if (i < S.N * 0.14) { const k = live[i % live.length], p = NODES[k], q = 0.02; put([...p.map((x) => x + gauss(r) * q), 0], null, 0, 0, hue(V.get(k)), k < 5 ? 1.8 : 1.4); return; }
      const u = r(), e = cum.findIndex((c) => u <= c), [a, b] = s.net[e < 0 ? 0 : e], I = currents[e < 0 ? 0 : e], [p, q] = I >= 0 ? [NODES[a], NODES[b]] : [NODES[b], NODES[a]], w = 0.006 + 0.012 * Math.sqrt(Math.abs(I)), j = [0, 1, 2].map(() => gauss(r) * w);
      put([...p.map((x, n) => x + j[n]), 0], [...q.map((x, n) => x + j[n]), 0], r(), 0.05 + Math.abs(I) * 0.9, hue((V.get(a) + V.get(b)) / 2), 0.95);
    });
  },
  marks(s) { return NODES.map((p, i) => s.gone.has(i) ? null : i === 0 ? { p, text: "in" } : i === 3 ? { p, text: "out" } : i < 5 ? null : { p, button: `Remove inner junction ${i - 4}`, act: () => s.remove(i) }).filter(Boolean); },
  read: (s) => [["Resistance, in to out", s.f ? s.f.R.toFixed(12) : "", "still"], ["Before you touched it", START.toFixed(12)], ["Junctions inside", String(6 - s.gone.size)], ["Wires", String(s.net.length)]],
  say: (s) => s.gone.size === 0 ? "Current runs from in to out through wires you can see. Tap an inner junction to take it out." : s.gone.size < 6 ? "The junction is gone and its neighbours are rewired. From outside, nothing you can measure has changed." : "Nothing is left inside. Five terminals and ten wires now answer every question the whole network could.",
};

/* 4. The slits */
const G = { x: -0.62, screen: 0.86 };
const slits = {
  id: "slits", hue: 0.03, live: true,
  controls: [{ id: "g", label: "How closely you watch the slits", min: 0, max: 1, step: 0.01, value: 0, fmt: (v) => pct(v).replace(".0", "") }, { id: "d", label: "Distance between slits", min: 0.12, max: 0.9, step: 0.01, value: 0.42, fmt: (v) => v.toFixed(2) }, { id: "k", label: "Waves per unit length", min: 3, max: 14, step: 0.1, value: 7, fmt: (v) => v.toFixed(1) }],
  enter(S, s) { settleAngles(S); look(S, { zoom: 1.02 }); S.world = { mode: 0, backdrop: "waves", px: 1.3, gain: 0.9, rate: 2.6 }; this.change(S, s); },
  change(S, s) {
    const k = s.k * TAU, { V } = visibility(s.g), L = G.screen - G.x, n = 700, cdf = [0], I = []; S.P = [s.d, k, V, G.x]; S.Q = [G.screen, 0, 0, 0];
    for (let i = 0; i < n; i++) { const y = ((i + 0.5) / n * 2 - 1) * 1.15; I[i] = slitIntensity(y, { d: s.d, k, L, V }) * Math.exp(-((y / 0.85) ** 4)); cdf[i + 1] = cdf[i] + I[i]; }
    const top = 4 / L; let c = 0;
    place(S, (i, r, put) => {
      // Points land where the wave says: draw from the intensity, in even steps.
      const u = ((i + r()) / S.N) * cdf[n]; while (c < n - 1 && cdf[c + 1] < u) c++;
      const y = ((c + r()) / n * 2 - 1) * 1.15, side = r() < 0.5 ? 1 : -1;
      if (i % 9 === 0) put([G.x, side * s.d / 2, 0, 0], [G.screen, y, 0, 0], r(), 0.5, 0.08, 1.2);
      else put([G.screen + 0.01 + Math.sqrt(r()) * 0.62 * I[c] / top, y, 0, 0], null, 0, 0, 0.05 + 0.18 * (1 - I[c] / top), 0.95);
    });
  },
  read: (s) => { const { V, D } = visibility(s.g); return [["Stripe contrast V", V.toFixed(3), V > 0.5 ? "moves" : ""], ["Path knowledge D", D.toFixed(3)], ["V² + D²", (V * V + D * D).toFixed(3), "still"]]; },
  say: (s) => s.g < 0.05 ? "Nobody is watching. Each point goes through as a wave, and the landings pile up in stripes." : s.g < 0.95 ? "You are learning which slit each point used. The stripes fade by exactly as much as you know." : "Now you know every path, and the stripes are gone. In this model nothing pushed the points; knowing was enough.",
};

/* 5. The round */
const solids = {
  id: "round", hue: 0.55, live: true, spin: 0.09, spin4: 0.16,
  controls: [{ type: "choice", id: "shape", label: "Shape", value: "cell", options: [["cell", "600-cell, 4D"], ["e8", "E8, 8D"], ["leech", "Leech, 24D"]] }, { id: "w", label: "Turn through the fourth dimension", min: 0, max: 1, step: 0.002, value: 0, fmt: (v) => `${Math.round(v * 360)}°` }],
  enter(S, s) { settleAngles(S); s.auto = 0; s.made = null; look(S, { yaw: 0.3, pitch: 0.35, cam: 4, zoom: 0.92, d4: 2.6 }); this.change(S, s); },
  change(S, s) {
    if (s.made === s.shape) return; s.made = s.shape;
    if (s.shape === "cell") { S.world = { mode: 0, px: 1.45, gain: 1.15, rate: 1.6 }; Object.assign(S.goal, { d4: 2.6, zoom: 0.92 }); const { V, E } = cell600(); wire(S, V, E, { hue: (a, b) => 0.5 + 0.22 * (V[a][3] + V[b][3]), corner: 0.2 }); }
    if (s.shape === "e8") { S.world = { mode: 0, px: 1.25, gain: 1.25, rate: 1.6 }; S.goal.d4 = 2.8; const { V, E } = e8(); wire(S, V, E, { hue: (a, b) => (a < 120 && b < 120 ? 0.02 : a >= 120 && b >= 120 ? 0.68 : 0.34), corner: 0.12, size: 0.95, blur: 0.0015 }); }
    if (s.shape === "leech") {
      S.world = { mode: 0, px: 1.2, gain: 0.72, rate: 1.5, spin: 0, white: 0.1 }; look(S, { cam: 4, zoom: 1 }); const { data, n } = leech(), M = shadow23(1, 5), q = 0.3;
      place(S, (i, r, put) => { const k = i < n ? i : Math.floor(r() * n), o = 24 * k, p = [0, 0, 0, 0]; for (let a = 0; a < 4; a++) { let t = 0; for (let j = 0; j < 24; j++) t += M[a][j] * data[o + j]; p[a] = t * q; } put(p, null, 0, 0, k < 1104 ? 0.02 : 0.42 + 0.5 * Math.min(1, Math.hypot(p[0], p[1])), k < 1104 ? 4.6 : i < n ? 0.95 : 0.02); });
    }
  },
  tick(S, s, dt) { if (s.shape === "leech") { S.goal.xw = s.w * TAU; S.goal.zw = 0; return; } s.auto = (s.auto || 0) + dt * this.spin4; const a = s.auto + s.w * TAU; S.goal.xw = a; S.goal.zw = a * 0.62; },
  read: (s, S) => ({
    cell: [["Corners", "120"], ["Edges", "720"], ["Nearest neighbours meet at", "36°", "still"], ["Widest gap closes the circle?", "never", "moves"]],
    e8: [["Corners", "240"], ["Edges", "6,720"], ["Nearest neighbours meet at", "60°", "still"], ["Widest gap closes the circle?", "yes, at 45°", "still"]],
    leech: [["Arrows", "196,560"], ["Drawn here", Math.min(196560, Math.floor(S.N * S.share)).toLocaleString("en")], ["Nearest neighbours meet at", "60°", "still"], ["Widest gap closes the circle?", "never", "moves"]],
  })[s.shape],
  say: (s) => ({ cell: "120 corners, every one the same as every other. You are seeing its shadow in three dimensions as it turns in four.", e8: "All 240 arrows of E8. Shadowed into four dimensions it becomes two copies of the 600-cell, one smaller by the golden ratio.", leech: "Every grain is one of the spheres that touch a central sphere in 24 dimensions. The 23-fold flower is a real symmetry of the arrangement." })[s.shape],
};

/* 6. The golden */
const golden = {
  id: "golden", hue: 0.14, live: false, spin: 0,
  controls: [{ id: "turn", label: "Turn toward the hidden directions", min: 0, max: 1, step: 0.002, value: 0, fmt: (v) => `${Math.round(v * 90)}°` }, { id: "shift", label: "Slide the slice", min: 0, max: 1, step: 0.005, value: 0.2, fmt: (v) => v.toFixed(2) }, { type: "button", label: "Grow by the golden ratio", act: (s) => s.set("level", s.level >= 2 ? 0 : s.level + 1) }],
  init(s) { s.level = 0; },
  enter(S, s) { settleAngles(S); look(S, { cam: 4, zoom: 1.5 }); S.world = { mode: 0, px: 1.3, gain: 1.1, rate: 2.2 }; s.made = null; this.change(S, s); },
  change(S, s) {
    const a = s.shift, far = s.turn > 0.86, key = `${a}/${far}`; if (s.made !== key) {
      s.made = key; const g = [0.17 + a * 0.9, 0.29 - a * 0.4, 0.11 + a * 0.25, 0.21 - a * 0.55, 0.22 - a * 0.2], T = penrose(g, far ? 24 : 6.4), k = 0.082; s.tiles = T.tiles;
      if (far) { // corners only, sorted by the sum of their five labels: four sums, four pentagons, set side by side
        const V = T.corners.map((n) => { const p = split5(n), t = n.reduce((x, y) => x + y); return { p: [0, 0, p[2] * 0.15 + (t - 3.5) * 0.44, p[3] * 0.15], t }; });
        place(S, (i, r, put) => { const v = V[i % V.length]; put(v.p.map((x) => x + gauss(r) * 0.0012), null, 0, 0, 0.3 + 0.16 * (v.t - 2), 1); });
      } else {
      const at = (n) => split5(n).map((x) => x * k), seg = T.edges.map(([m, n]) => { const p = at(m), q = at(n), i = m.findIndex((x, j) => x !== n[j]); return { p, q, i, h: Math.hypot(p[0], p[1]) }; }).sort((x, y) => x.h - y.h || Math.atan2(x.p[1], x.p[0]) - Math.atan2(y.p[1], y.p[0]));
      const V = T.corners.map((n) => ({ p: at(n), s: n.reduce((x, y) => x + y) }));
      place(S, (i, r, put) => { if (i < 0.2 * S.N) { const v = V[i % V.length], q = 0.007; put(v.p.map((x) => x + gauss(r) * q), null, 0, 0, 0.42 + 0.075 * (v.s - 2), 1.7); } else { const e = seg[i % seg.length], j = [0, 0, 0, 0].map(() => gauss(r) * 0.0022); put(e.p.map((x, n) => x + j[n]), e.q.map((x, n) => x + j[n]), r(), 0, 0.02 + e.i * 0.055, 0.95); } });
      }
    }
    S.goal.yaw = s.turn * Math.PI / 2; S.goal.yw = s.turn * Math.PI / 2; S.goal.zoom = (1.5 * PHI ** (s.level * 2)) / PHI ** (s.level ? 1 : 0) * (far ? 0.8 / (1 + s.level) : 1 + 0.6 * s.turn ** 3);
  },
  read: (s) => [["Tiles in view", (s.tiles || 0).toLocaleString("en")], ["Shapes used", "2"], ["Repeats after", "never", "moves"], ["Zoom", `φ^${s.level * 2 - (s.level ? 1 : 0)}`]],
  say: (s) => s.turn > 0.9 ? "Seen from the hidden side, the endless pattern lands inside four small pentagons, drawn here side by side. They are the whole rule book." : s.turn > 0.05 ? "The pattern is a flat slice through a perfectly ordinary five-dimensional grid. Keep turning." : "Two shapes fill the plane, in order, and the arrangement never repeats. Turn it to see where the order comes from.",
};

/* 7. The flock */
const SIGMA = 0.55, KC = syncThreshold(SIGMA);
const flock = {
  id: "flock", hue: 0.75, live: true, spin: 0.1,
  controls: [{ id: "K", label: "How much each one listens", min: 0, max: 2.4, step: 0.01, value: 0.3, fmt: (v) => v.toFixed(2) }, { type: "button", label: "Startle them", act: (s) => { s.scatter = 1; s.mix = 1; for (let i = 0; i < s.th.length; i++) s.th[i] = Math.random() * TAU; } }],
  init(s) { const r = rng(5), n = 3000; s.th = Float32Array.from({ length: n }, () => r() * TAU); s.om = Float32Array.from({ length: n }, () => gauss(r) * SIGMA); s.R = 0.03; s.psi = 0; },
  enter(S, s) {
    settleAngles(S); look(S, { yaw: 0.4, pitch: 0.62, cam: 3.6, zoom: 0.98 }); S.world = { mode: 5, px: 1.5, gain: 1.5, white: 0, rate: 1.4 }; S.P = [s.K, 2.1, 1, 0];
    // The crowd rides a band with three half-twists, so near and far birds share one surface. C.z is each bird's own speed.
    s.mix = 1; place(S, (i, r, put) => { const a = r() * TAU, b = (r() * 2 - 1) * (0.42 + 0.1 * Math.sin(2 * a)), t = 1.5 * a, f = 0.03 + 0.05 * r() ** 4, R0 = 0.86 + b * Math.cos(t); put([R0 * Math.cos(a) * 1.12 + gauss(r) * f, b * Math.sin(t) * 1.25 + 0.12 * Math.sin(2 * a) + gauss(r) * f, R0 * Math.sin(a) + gauss(r) * f, 0], null, 0, 0, gauss(r) * SIGMA, i < S.N * 0.05 ? 3.1 : 0.42); });
  },
  change(S, s) { S.P = [s.K, 2.1, 1, 0]; },
  tick(S, s, dt) {
    let c = 0, q = 0; for (let i = 0; i < s.th.length; i++) { s.th[i] += dt * (2.1 + s.om[i] + s.K * s.R * Math.sin(s.psi - s.th[i])); c += Math.cos(s.th[i]); q += Math.sin(s.th[i]); }
    s.R = Math.hypot(c, q) / s.th.length; s.psi = Math.atan2(q, c); if (s.scatter > 0) s.scatter -= dt * 1.2; S.P = [s.scatter > 0 ? -2.5 : s.K, 2.1, 1, 0]; S.Q = [s.scatter > 0 ? 0.8 : s.R, s.psi, s.mix > 0 ? 1 : 0, 0]; s.mix = 0;
  },
  read: (s) => [["Agreement", pct(s.R), s.R > 0.4 ? "still" : "moves"], ["Listening needed", KC.toFixed(3)]],
  say: (s) => s.K < KC * 0.92 ? "Everyone keeps their own time. However long you wait, the crowd never agrees." : s.K < KC * 1.12 ? "This is the tipping point. A few have found each other, and the rest are deciding." : "They pulse as one. Nobody is leading, and nobody was told the beat.",
};

/* 8. The pattern */
const pattern = {
  id: "pattern", hue: 0.36, live: true,
  controls: [{ id: "rho", label: "How much faster the second substance spreads", min: 1, max: 9, step: 0.05, value: 4.6, fmt: (v) => `${v.toFixed(2)}×` }, { type: "button", label: "Wipe it clean", act: (s) => { s.wipe = true; } }],
  enter(S, s) {
    settleAngles(S); look(S, { yaw: 0.25, pitch: 0.92, cam: 3.4, zoom: 1.04 }); S.world = { mode: 2, pattern: 14, px: 1.35, gain: 1.05, rate: 5 }; S.seedPattern(); this.change(S, s);
    const n = Math.floor(Math.sqrt(S.N)); place(S, (i, r, put) => put([((i % n + r()) / n - 0.5) * 2.5, ((Math.floor(i / n) + r()) / n - 0.5) * 2.5, 0, 0], null, 0, 0, 0.5, 0.95));
  },
  change(S, s) { const dx = 0.75; S.P = [s.rho, Math.min(0.045, (0.2 * dx * dx) / s.rho), 1 / (dx * dx), 0]; S.Q = [0.13, 0.4, -1, -1]; if (s.wipe) { s.wipe = false; S.seedPattern(); } },
  point(S, s, px, py) { // where the pointer meets the tilted sheet
    const [x, y] = S.unproject(px, py), a = S.view.yaw, b = S.view.pitch, c = S.view.cam; if (px < 0) { S.Q[2] = -1; return; }
    // Ray from (0,0,c) through (x·c, y·c, 0) in view space, met with the plane through the origin whose normal is R·z.
    const rot = ([u, v, w]) => { const X = Math.cos(a) * u - Math.sin(a) * w, Z = Math.sin(a) * u + Math.cos(a) * w; return [X, Math.cos(b) * v - Math.sin(b) * Z, Math.sin(b) * v + Math.cos(b) * Z]; };
    const n = rot([0, 0, 1]), ex = rot([1, 0, 0]), ey = rot([0, 1, 0]), o = [0, 0, c], d = [x, y, -c], dot = (p, q) => p[0] * q[0] + p[1] * q[1] + p[2] * q[2], t = -dot(o, n) / dot(d, n), h = d.map((v, i) => o[i] + t * v);
    S.Q[2] = dot(h, ex) * S.Q[1] + 0.5; S.Q[3] = dot(h, ey) * S.Q[1] + 0.5;
  },
  read: (s) => { let q = 0, g = -9; for (let i = 1; i < 300; i++) { const v = growth(i / 100, s.rho); if (v > g) { g = v; q = i / 100; } } return [["Exact threshold", `${TURING.threshold.toFixed(4)}×`], ["Best-growing ripple", s.rho > TURING.threshold ? `one per ${(TAU / Math.sqrt(q)).toFixed(1)} units` : "none", s.rho > TURING.threshold ? "moves" : "still"]]; },
  say: (s) => s.rho < TURING.threshold ? "Below the threshold, spreading does what you expect. Every bump fades to flat. Draw one and see." : "Above the threshold, spreading builds. A flat, even mixture cannot stay flat. Draw on it.",
};

/* 9. The cliff */
const cliff = {
  id: "cliff", hue: 0.22, live: true,
  controls: [{ id: "zoom", label: "Zoom toward the last digits", min: 0, max: 14, step: 1, value: 0, fmt: (v) => `${(2 ** v).toLocaleString("en")}×`, act: (s) => { s.dive = 99; } }],
  enter(S, s) { settleAngles(S); look(S, { yaw: -0.5, pitch: 0.86, cam: 3.4, zoom: 1.02 }); S.world = { mode: 0, px: 1.4, gain: 1.05, rate: 3 }; s.made = -1; s.wait = 0; this.change(S, s); },
  change(S, s) {
    if (s.made === s.zoom) return; s.made = s.zoom; const n = 128, P = cliffPatch(n, 14 - s.zoom); s.bad = P.bad; s.total = n * n; let m = 0; for (const h of P.height) m = Math.max(m, Math.abs(h));
    const errs = []; P.wrong.forEach((w, k) => w && errs.push(k));
    // The verdict is a cliff: high ground for yes, low for no. Each wrong verdict stands up as a pillar.
    place(S, (i, r, put) => {
      const e = (i / 7) % Math.max(errs.length, 14), err = i % 7 === 0 && e < errs.length, k = err ? errs[e] : i % (n * n), x = ((k % n + r()) / n - 0.5) * 2.5, y = ((Math.floor(k / n) + r()) / n - 0.5) * 2.5, h = P.height[k] / m, z = 0.2 * (P.height[k] > 0 ? 1 : -1) + 0.16 * h;
      if (err) { const wide = 1.1 / n, u = r(); put([x + gauss(r) * wide, y + gauss(r) * wide, -0.25 + 0.85 * u, 0], null, 0, 0, 0.25 - 0.1 * u, 1.5); }
      else if (Math.abs(h) < 1.6 / n && i % 2) put([x, y, (r() * 2 - 1) * 0.2, 0], null, 0, 0, 0.68, 1); else put([x, y, z, 0], null, 0, 0, h > 0 ? 0.6 : 0.76, 0.95);
    });
  },
  // The first visit falls in on its own, one doubling at a time, until the visitor takes over.
  tick(S, s, dt) { s.dive ??= 0; if (s.dive > 12) return; s.wait += dt; if (s.wait < (s.dive ? 0.42 : 1.6)) return; s.wait = 0; s.dive = Math.max(s.dive, s.zoom) + 1; if (s.dive <= 12) s.set("zoom", s.dive); },
  read: (s) => [["Tests on screen", (s.total || 0).toLocaleString("en")], ["Your computer is wrong on", String(s.bad ?? 0), s.bad ? "wrong" : "still"], ["Size of one step", `2^−${22 + s.zoom}`]],
  say: (s) => s.zoom < 6 ? "On the high ground the answer is yes, on the low ground it is no. A red pillar marks a wrong answer." : s.zoom < 11 ? "Closer. The edge has begun to fray, because your machine can only write down some numbers." : "The floor of arithmetic. Red pillars are places where your own computer just gave the wrong sign.",
};

/* 10. The island */
const island = {
  id: "island", hue: 0.47, live: false,
  controls: [{ id: "K", label: "How many squares you check", min: 2, max: 12, step: 1, value: 2 }, { type: "toggle", id: "follow", label: "Follow the island down", value: true }],
  enter(S, s) { settleAngles(S); look(S, { yaw: 0.3, pitch: 0.8, cam: 3.4, zoom: 1.04 }); S.world = { mode: 0, px: 1.4, gain: 1.05, rate: 2.4 }; this.change(S, s); },
  change(S, s) {
    const w = s.follow ? islandWindow(s.K) : [0, 17 / 12, 0, 0.7]; s.win = w; let alive = 0; const n = 150, ok = new Uint8Array(n * n);
    for (let j = 0; j < n; j++) for (let i = 0; i < n; i++) if (survives(w[0] + (w[1] - w[0]) * (i + 0.5) / n, w[2] + (w[3] - w[2]) * (j + 0.5) / n, s.K)) { ok[j * n + i] = 1; alive++; }
    s.alive = alive / (n * n); const land = []; ok.forEach((o, k) => o && land.push(k));
    place(S, (i, r, put) => {
      const up = land.length && i < S.N * 0.45, k = up ? land[i % land.length] : Math.floor(r() * n * n), x = (((k % n) + r()) / n - 0.5) * 2.4, y = ((Math.floor(k / n) + r()) / n - 0.5) * 2.4;
      if (up) { const t = r(); put([x, y, 0.42 * (t < 0.55 ? 1 : t), 0], null, 0, 0, 0.03 + 0.1 * (1 - t), 1.1); } else put([x, y, -0.05 + gauss(r) * 0.012, 0], null, 0, 0, 0.56 + 0.05 * Math.sin(x * 9 + y * 5), ok[k] ? 0.2 : 0.6);
    });
  },
  read: (s) => { const w = s.win || [0, 1, 0, 1], d = Math.max(2, 1 - Math.floor(Math.log10(w[1] - w[0]))); return [["Energy, still possible", `${w[0].toFixed(d)} to ${w[1].toFixed(d)}`, "moves"], ["Certified in this repository", "1.392349 to 1.392352", "still"], ["Magnified", `${Math.round((17 / 12) / (w[1] - w[0])).toLocaleString("en")}×`]]; },
  say: (s) => s.K <= 3 ? "Each spot is a guess about a quantum particle: its energy, and how far it strays. The raised ground is what is still allowed." : s.K < 8 ? "Every extra check drowns more guesses. No equation has been solved, only impossible things removed." : "What survives is a speck around the true answer. The particle's energy, found by ruling out everything else.",
};

/* 11. The wall */
const wall = {
  id: "wall", hue: 0.93, live: true, spin: 0.05,
  controls: [{ type: "choice", id: "where", label: "Where to look", value: "out", options: [["out", "From outside"], ["in", "Fall inside"]], act: (s) => { s.fresh = true; } }, { id: "sigma", label: "How fast gravity switches off", min: 0, max: 1.6, step: 0.01, value: 0.2, fmt: (v) => `σ = ${v.toFixed(2)}`, act: (s) => { if (s.where === "out") { s.set("where", "in"); s.fresh = true; } } }],
  enter(S, s) { settleAngles(S); s.fresh = true; look(S, {}); this.change(S, s); },
  change(S, s) {
    if (s.fresh) {
      s.fresh = false;
      if (s.where === "out") { Object.assign(S.goal, { yaw: 0.35, pitch: 0.13, cam: 3.2, zoom: 1 }); S.world = { mode: 0, backdrop: "hole", px: 0.9, gain: 0.35, calm: true, rate: 1.2 }; place(S, (i, r, put) => { const a = r() * TAU, z = r() * 2 - 1, q = Math.sqrt(1 - z * z), R = 2.2 + r(); put([R * q * Math.cos(a), R * z, R * q * Math.sin(a), 0], null, 0, 0, r(), r() < 0.02 ? 1.4 : 0.25); }); }
      else {
        Object.assign(S.goal, { yaw: 0.6, pitch: 0.32, cam: 3.6, zoom: 0.98 }); S.world = { mode: 7, px: 1.4, gain: 0.95, rate: 2.4 };
        // Nested shells with a wedge cut away so you can see in.
        const shells = [0.34, 0.5, 0.68, 0.88, 1.1, 1.34, 1.6]; place(S, (i, r, put) => { let a, z; do { a = r() * TAU; z = r() * 2 - 1; } while (Math.cos(a - 0.95) > 0.35 && z > -0.55); const q = Math.sqrt(1 - z * z), R = shells[i % shells.length] + gauss(r) * 0.004; put([R * q * Math.cos(a), R * z, R * q * Math.sin(a), 0], null, 0, 0, 0.5, 0.85); });
      }
    }
    if (s.where === "out") { S.P = [3, 9.5, 1.55, 3]; S.Q = [0, 0, 0, 0]; } else { S.P = [s.sigma, 0.5, 9, 1]; S.Q = [0, 0.66, 0, 0]; }
  },
  read: (s) => s.where === "out" ? [["Shadow", "2.6 × the horizon"], ["Light orbits at", "1.5 × the horizon"]] : [["Ripples stay calm", s.sigma <= 1 / 3 ? "yes" : "no", s.sigma <= 1 / 3 ? "still" : "wrong"], ["Bending stays finite", s.sigma > 1 ? "yes" : "no", s.sigma > 1 ? "still" : "wrong"], ["Both at once", "no setting", "wrong"]],
  say: (s) => s.where === "out" ? "Every pixel is a light ray, bent by a black hole of standard general relativity. The ring above it is the far side of the disk." : s.sigma <= 1 / 3 ? "Ripples pass through calmly, and the centre still tears: nothing limits how sharply space bends." : s.sigma <= 1 ? "Now ripples run away near the core, and the centre still tears. This is the worst of both." : "The centre is tamed at last. In exchange, ripples in the inner region run away.",
};

/* 12. The map of everything, as points */
// `lit`, if given, is the set of works to keep bright; the rest fade to embers.
export function constellation(S, works, themes, lit) {
  const P = starMap(works, themes), on = (k) => !lit || lit.has(k), at = new Map(works.map((w, i) => [w.id, i])), links = [];
  works.forEach((w, i) => (w.related || []).forEach((id) => { const j = at.get(id); if (j !== undefined && j !== i && (!lit || (lit.has(i) && lit.has(j)))) links.push([i, j]); }));
  place(S, (i, r, put) => {
    if (i < S.N * 0.42) { const k = i % P.length, q = 0.012 + 0.03 * r() ** 3, w = works[k]; put(P[k].map((x) => x + gauss(r) * q), null, 0, 0, themes[w.theme].hue + gauss(r) * 0.012, on(k) ? 1.5 : 0.28); }
    else if (i < S.N * 0.72 && links.length) { const [a, b] = links[i % links.length]; put([...P[a]], [...P[b]], r(), 0.02, themes[works[a].theme].hue, 0.6); }
    else { const k = Math.floor(r() * P.length); put(P[k].map((x) => x + gauss(r) * 0.2), null, 0, 0, themes[works[k].theme].hue, on(k) ? 0.42 : 0.12); }
  });
  return P;
}
// Works gather round their theme; the themes sit round a sphere.
export function starMap(works, themes) {
  const names = Object.keys(themes), seen = {};
  return works.map((w) => { const t = names.indexOf(w.theme), k = (seen[w.theme] = (seen[w.theme] ?? -1) + 1), y = 1 - (2 * (t + 0.5)) / names.length, a = t * TAU / PHI, q = Math.sqrt(1 - y * y), c = [0.92 * q * Math.cos(a), 0.8 * y, 0.92 * q * Math.sin(a)], b = k * 2.39996, rr = 0.075 * Math.sqrt(k + 0.6), h = ((k * 0.618) % 1 - 0.5) * 0.3; return [c[0] + rr * Math.cos(b), c[1] + h, c[2] + rr * Math.sin(b), 0]; });
}
const close = { id: "answer", hue: 0.0, live: true, spin: 0.06, enter(S) { settleAngles(S); look(S, { yaw: 0, pitch: 0.18, cam: 3.6, zoom: 0.95 }); S.world = { mode: 0, px: 1.4, gain: 1, rate: 1.1 }; if (this.works) constellation(S, this.works, this.themes); } };

export const WORLDS = [plate, net, cone, cut, slits, solids, golden, flock, pattern, cliff, island, wall, close];
