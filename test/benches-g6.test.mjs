import test from "node:test";
import assert from "node:assert/strict";
const load = (id) => import(`../site/assets/benches/${id}.js`);
const near = (a, b, tol, msg) => assert.ok(Math.abs(a - b) <= tol, `${msg ?? ""} got ${a}, want ${b} within ${tol}`);
const rel = (a, b, tol, msg) => near(a / b, 1, tol, msg);

test("every bench has the shape the kit needs", async () => {
  for (const id of ["entropic-madelung-intake", "entropic-madelung-wall-refuted", "entropic-madelung-repaired-wall", "entropic-madelung-rotation", "entropic-madelung-dirac-torsion", "entropic-madelung-obstructions", "entropic-madelung-connections", "anthology", "expedition-double-slit-continuum", "expedition-synthesis", "thesis", "audit-2026-11-22"]) {
    const { default: d } = await load(id); assert.equal(typeof d.draw, "function", id); assert.equal(typeof d.say, "function", id); assert.ok(d.controls.length >= 2 && d.controls.length <= 5, id);
  }
});
test("intake: averaging 16 looks quarters the roughness, repeated grain sets a floor", async () => {
  const { layers, expected } = await load("entropic-madelung-intake"), L = layers(3, 1500, 32), std = (n, rho) => { let t = 0; for (let p = 0; p < 1500; p++) t += L.mean(p, n, 0, rho) ** 2; return Math.sqrt(t / 1500); };
  near(expected(16, 0), 0.25, 1e-12); near(std(1, 0), 1, 0.06); near(std(16, 0), 0.25, 0.02); near(std(32, 0.25), 0.523, 0.03);
});
test("Kerr: horizons, surface gravity and the ring", async () => {
  const { horizons, tide, alarm } = await load("entropic-madelung-wall-refuted"), h = horizons(0.8);
  near(h.outer, 1.6, 1e-12); near(h.inner, 0.4, 1e-12); near(h.kappa, 0.75, 1e-12); assert.equal(horizons(1).kappa, 0);
  const a = 0.1; near(horizons(a).kappa, 1 / a ** 2 - 3 / 4 - a ** 2 / 16, 1e-3); // published small-spin series
  near(tide(2, 0, 0).size, 1 / 8, 1e-12); assert.ok(tide(0.8001, 0, 0.8).size > 1e4); assert.equal(alarm(), 1);
});
test("round wall hole and mass inflation match the study's tables", async () => {
  const { inflate, at, innerHorizon } = await load("_g6"), { outerHorizon } = await load("entropic-madelung-repaired-wall"), log = innerHorizon("log"), gr = innerHorizon("gr");
  near(log.r, 0.738679, 1e-6); near(log.kappa, 0.89382, 1e-5); near(gr.r, 0.6838, 1e-4); near(gr.kappa, 0.6764, 1e-4); near(outerHorizon("log"), 1.85009, 2e-3);
  const e = inflate({ end: 48, dx: 0.2, dv: 0.1 }).rows; rel(at(e, 30, "m"), 19.1, 0.02); rel(at(e, 36, "m"), 484, 0.02); rel(at(e, 48, "m"), 484799, 0.02); rel(at(e, 48, "tidal"), 7.8e18, 0.05);
  const l = inflate({ kind: "log", end: 88, dx: 0.2, dv: 0.1 }).rows; rel(at(l, 50, "m"), 8.37, 0.01); rel(at(l, 88, "m"), 21.1, 0.01); rel(at(l, 50, "tidal"), 7.6e-3, 0.05); rel(at(l, 88, "tidal"), 1e-15, 0.1);
});
test("ripples: horizons, sign change and published growth", async () => {
  const { horizons, border, speed2, y, dive, growth10 } = await load("entropic-madelung-rotation"), h = horizons(1);
  near(h.outer, 1.85009, 2e-5); near(h.inner, 0.738679, 1e-6); near(border(), 1.44225, 1e-5); near(speed2(border()), 0, 1e-12); near(y(h.inner), 2.48, 0.01); assert.equal(horizons(0.69), null);
  for (const [l, g] of [[5, 5.2], [10, 10.0], [20, 19.3]]) near(growth10(dive(l, 1.413, 0.753)), g, 0.05, `l=${l}`); near(growth10(dive(20, 1.413, 0.753, 1, false)), 0, 0.01);
});
test("torsion: mass and pressure change, the growth rate does not", async () => {
  const { run, rate } = await load("entropic-madelung-dirac-torsion"), a = run(1000).rows, b = run(-1000).rows, end = (r) => r[r.length - 1];
  rel(end(a).m, 4852, 0.01); rel(end(b).m, 4436, 0.01); rel(end(a).push, 3.57e7, 0.02); rel(end(b).push, -3.27e7, 0.02); near(rate(a), 0.5664, 1e-3); near(rate(b), 0.5664, 1e-3);
});
test("cat map: blurred entropy forwards, backwards and with forgetting", async () => {
  const { story } = await load("entropic-madelung-obstructions"), H = story(false).map((q) => q.H), F = story(true).map((q) => q.H);
  for (const [t, v] of [[0, 2.197], [1, 3.5], [2, 4.394], [3, 4.394], [4, 3.778], [20, 2.197]]) { near(H[20 + t], v, 5e-4); near(H[20 - t], v, 5e-4); }
  for (let t = 20; t < 40; t++) assert.ok(F[t + 1] >= F[t] - 1e-12); near(F[40], Math.log(225), 1e-4);
});
test("one dial: thresholds, cap and mass powers", async () => {
  const { speed2, curvature, cap, massPower } = await load("entropic-madelung-connections");
  near(speed2(1 / 3), 0, 1e-12); assert.ok(speed2(0.3) > 0 && speed2(0.4) < 0); [[1 / 4, 4], [1 / 3, 3], [1 / 2, 2], [2 / 3, 1.5]].forEach(([s, p]) => near(massPower(s), p, 1e-12));
  assert.equal(curvature(7, 0), 7); near(curvature(2, 1), 2 * Math.log(2), 1e-12); assert.ok(curvature(1e12, 1.5) < cap(1.5) && curvature(1e12, 0.9) > 10);
});
test("effective rank: 8 for independent, 2 for one shared rhythm, low for unrelated drifts", async () => {
  const { rank, noise } = await load("anthology"), sine = Array.from({ length: 8 }, (_, c) => Array.from({ length: 400 }, (_, i) => Math.sin(2 * Math.PI * (i / 40 + c / 8))));
  near(rank(sine).r, 2, 1e-9); near(rank(Array.from({ length: 8 }, (_, c) => Array.from({ length: 256 }, (_, i) => Math.cos((2 * Math.PI * (c + 1) * i) / 256)))).r, 8, 1e-9);
  assert.ok(rank(Array.from({ length: 8 }, (_, c) => Array.from(noise(40 + c)))).r > 6.5); assert.ok(rank(Array.from({ length: 8 }, (_, c) => Array.from({ length: 300 }, (_, i) => (c % 2 ? -1 : 1) * i * (1 + c)))).r < 1.001);
});
test("double slit: exact 3-4-5 point and the eraser's halves", async () => {
  const { contrast, knowledge, screen, sorted } = await load("expedition-double-slit-continuum");
  near(contrast(0.5), 3 / 5, 1e-12); near(knowledge(0.5), 4 / 5, 1e-12); near(contrast(0.3) ** 2 + knowledge(0.3) ** 2, 1, 1e-12); assert.ok(contrast(0.5) ** 2 + knowledge(0.5, 0) ** 2 < 1);
  for (const p of [0, 1, 2.5]) { const [a, b] = sorted(p, 1); near(a, (1 + Math.cos(p)) / 4, 1e-12); near(b, (1 - Math.cos(p)) / 4, 1e-12); near(a + b, 0.5, 1e-12); const [c, d] = sorted(p, 0.4); near(c + d, screen(p, 0.4), 1e-12); }
});
test("detectors: the old one is fooled by drifts, the repaired one is not", async () => {
  const { pair, similarity, detect } = await load("expedition-synthesis"); let worst = -9;
  for (let i = 1; i <= 8; i++) { worst = Math.max(worst, detect(...pair("drift", i)).z); assert.ok(detect(...pair("linked", i)).z > 6); assert.equal(detect(...pair("late", i)).lag, 12); } assert.ok(worst < 3); assert.ok(similarity(...pair("drift", 1)) > 0.98);
});
test("two routes: the chaos gap is 4 × variance, diffusion agrees more as the pattern smooths", async () => {
  const { seedField, defect, variance, zoom, chaos, smooth } = await load("thesis"), x = seedField(), a = zoom(chaos(x), 8), m = zoom(x, 8), v = variance(x, 8);
  a.forEach((q, i) => near(q - 4 * m[i] * (1 - m[i]), -4 * v[i], 1e-12)); near(defect(x, 8, "wild"), 4 * Math.max(...v), 1e-12);
  let s = x; for (let i = 0; i < 2000; i++) s = smooth(s); assert.ok(defect(s, 8, "mix") < defect(x, 8, "mix") / 5); assert.equal(defect(x, 1, "wild"), 0);
});
test("audit: a fresh solver confirms 400 of 400 and exposes a planted mistake", async () => {
  const { cases, agree } = await load("audit-2026-11-22"), c = cases(400); assert.equal(c.filter((q) => agree(q.good, q.fresh)).length, 400); assert.ok(c.filter((q) => agree(q.bad, q.fresh)).length < 20);
});

test("clock wall: bounces with charge, ends without it, and matches the study's table", async () => {
  const { interior, floor } = await import("../site/assets/benches/entropic-madelung-clock-wall.js"), near = (a, b, e) => assert.ok(Math.abs(a - b) <= e, `${a} is not ${b}`);
  for (const [q, cap, mu, T, low] of [[0.9, 30, 0, 40, 0.618], [0.1, 1000, 0, 40, 0.092], [0.9, 30, 0.3, 30, 0.4496], [0.5, 1000, 0.3, 30, 0.149]]) { const f = interior({ q, cap, mu, T }); assert.ok(!f.broke, `${q} ${mu}`); near(f.low, low, 0.0006); assert.ok(f.low >= floor(q, cap)); assert.ok(Math.abs(f.off) < 1e-3, `constraint ${f.off}`); }
  const bare = interior({ q: 0, cap: 1000 }); assert.ok(bare.broke); near(bare.end, 1.41, 0.01); assert.ok(bare.low < 0.01);
  const neg = interior({ q: 0.9, mu: -0.01 }); assert.ok(neg.broke); near(neg.end, 3.97, 0.02);
  const gr = interior({ q: 0.9, einstein: true }); assert.ok(gr.broke); near(gr.low, 1 - Math.sqrt(1 - 0.81), 1e-3);
});
