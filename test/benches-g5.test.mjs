// Checks for the g5 benches. Expected values are the studies' published numbers or
// hand-derived exact values, not a second copy of the code under test.
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
const B = "../site/assets/benches/", near = (a, b, tol = 1e-9, m = "") => assert.ok(Math.abs(a - b) <= tol, `${m} got ${a}, want ${b} ± ${tol}`);
test("directional friction: one-step kill and the 25-step ratios", async () => {
  const { critical, step, lossAfter } = await import(B + "anisotropic-symplectic-friction.js");
  near(critical(64), 49 / 64); near(step(64, 0.5, 0, [0.3, -0.9, 7, 11])[1], 0, 0);
  const base = lossAfter(64, 49 / 64, 0), r = (x, y) => lossAfter(64, x, y) / base;
  near(base, 0.02144, 5e-6); near(r(49 / 64, 49 / 64), 5.576, 1e-3); near(r(0, 0), 21.22, 5e-3); near(r(0.5, 0.5), 9.7, 5e-3); near(r(0, 49 / 64), 25.8, 5e-3);
});
test("right-angle box: 5/16, 0, −3/13", async () => {
  const m = await import(B + "curvature-triad-and-transform-crossover.js");
  near(m.cornerCos(-1, Math.log(2), Math.log(1.5)), 5 / 16); near(m.cornerCos(0, 0.7, 0.4), 0); near(m.cornerCos(1, Math.asin(3 / 5), Math.asin(5 / 13)), -3 / 13);
  for (const K of [-1, 0, 1]) near(m.midline(K, 0.6, m.legFor(K, 0.6, 0.4)), 0.4);
  assert.ok(m.cornerCos(1, 0.8, m.midline(1, 0.8, 0.8)) < 0 && m.cornerCos(-1, 0.8, m.midline(-1, 0.8, 0.8)) > 0);
});
test("smoothing: published biases", async () => {
  const { smooth, truth, miss } = await import(B + "third-difference-jerk-principle.js"), q = truth(1), e = (y) => [1, 2, 3].map((k) => miss(smooth(y, k), q)), clean = e(q), rough = e(q.map((v, t) => v + 2 * (-1) ** t));
  near(clean[0], 4559.4, 0.05); near(clean[1], 16.084, 5e-4); near(clean[2], 0, 1e-12); near(rough[0], 4551.9, 0.05); near(rough[1], 9.016, 5e-4); near(rough[2], 3.488, 5e-4);
});
test("π traps: nested, past Archimedes, five digits", async () => {
  const { trap, fixed, known, ONE } = await import(B + "continuum-core.js"), lt = ([a, b], [c, d]) => a * d < c * b, T = Array.from({ length: 8 }, (_, k) => trap(k));
  for (let k = 0; k < 7; k++) assert.ok(lt(T[k].lo, T[k + 1].lo) && lt(T[k + 1].hi, T[k].hi) && lt(T[k].lo, T[k].hi));
  assert.ok(lt([223n, 71n], T[2].lo) && lt(T[2].hi, [22n, 7n]) && lt([314159n, 100000n], T[2].lo) && lt(T[2].hi, [31416n, 10000n]));
  const width = (k) => Number(fixed(T[k].hi) - fixed(T[k].lo)) / Number(ONE); [3.217, 1.024e-3, 9.1e-7, 1.01e-9, 1.23e-12].forEach((w, k) => near(width(k) / w, 1, 6e-3, `k=${k}`));
  assert.equal(known(fixed(T[4].lo), fixed(T[4].hi)).slice(0, 11), "31415926535");
});
test("stretched map: answers stay, neighbours flip, repair floor 9", async () => {
  const { PTS, READ, nearest, answers, stretch, repairError } = await import(B + "gl-gauge-theory.js");
  assert.deepEqual(PTS.slice(0, 3), [[0, 0], [1, 0], [0, 2]]); for (const a of [1, 1.4, 1.95]) assert.equal(nearest(stretch(PTS, a))[0], 1); for (const a of [2.05, 3, 4]) assert.equal(nearest(stretch(PTS, a))[0], 2);
  const x = answers(PTS, READ).flat(), y = answers(stretch(PTS, 4), READ.map(([p, q]) => [p / 4, q])).flat(); x.forEach((v, i) => near(v, y[i]));
  near(repairError(0, 2.5), 9); for (let i = 0; i < 60; i++) for (let j = 0; j < 30; j++) assert.ok(repairError(i * 0.105, j * 0.2) >= 9 - 1e-12);
});
test("rooms: determinants and reach", async () => {
  const { boxVolume, rank } = await import(B + "isp-pure-init.js");
  assert.equal(boxVolume("push", [5, 7, 2]), -8); assert.equal(boxVolume("push", [0, 0, 1]), -1); assert.equal(boxVolume("stretch", [2, 3, 5]), 60); assert.equal(boxVolume("push", [4, 9, 0]), 0);
  assert.deepEqual([[1, 2, 3], [1, 2, 0], [1, 0, 0], [0, 0, 0]].map((v) => rank("push", v)), [3, 2, 1, 0]); assert.equal(rank("stretch", [0, 1, 1]), 2);
});
test("ghost notes: 0 at step 1, 4 at step 2", async () => {
  const { NOTE, roundDown, energy } = await import(B + "polymer-lean.js");
  assert.deepEqual(roundDown(NOTE, 2), [2, 0, 0, 0, -4, -2, -2, 0]); for (const k of [2, 4]) { near(energy(NOTE, k), 0); near(energy(roundDown(NOTE, 1), k), 0); near(energy(roundDown(NOTE, 2), k), 4); }
});
test("price of precision: held in flowing time, broken by ticks", async () => {
  const { priceFlow, priceTick, ticking } = await import(B + "pure-init-physics-pack.js"), t = ticking(0.9);
  near(t.product, 0.36 * 0.8 * Math.log(9)); assert.ok(t.product <= 96 / 125); near(t.floor, 32 / 25); near(priceTick(0.9), 0.6328 / 1.28, 1e-4); for (let p = 0.5; p < 0.99; p += 0.01) assert.ok(priceFlow(p) >= 1 - 1e-12);
});
test("wiring: −1, 0, +1 with equal weight and average", async () => {
  const { summary } = await import(B + "transverse-dag-theory.js"), rows = [summary([0.5, 0.125, 0.125, 0.125, 0.125], [1, 3, 3, 3, 3], "chain"), summary([0.25, 0.25, 0.25, 0.25], [2, 2, 2, 2], "chain"), summary([0.5, 0.5], [1, 3], "branch")];
  assert.deepEqual(rows.map((r) => [r.W, r.mean, r.k2 + 0]), [[1, 2, -1], [1, 2, 0], [1, 2, 1]]);
});
test("parallelogram law in every signature; the −2 orbit", async () => {
  const { defect, pell, Q10 } = await import(B + "signed-defect-daze-bridge.js"); let r = 5; const n = () => ((r = (r * 7919 + 13) % 104729) % 13) - 6;
  for (let i = 0; i < 400; i++) assert.equal(defect(n() * 5, [n(), n()], [n(), n()], [n(), n()]), 0);
  let p = [1, 0]; const seen = []; for (let i = 0; i < 4; i++) { p = pell(p); seen.push(p); assert.equal(Q10(-20, p), 10); } assert.deepEqual(seen, [[3, 2], [17, 12], [99, 70], [577, 408]]);
});
test("resistor square: 3/4, 1, gap 1/2; trees tie", async () => {
  const { potentials, fourPoint, randomTree } = await import(B + "after-the-proofs-derivative-and-non-tree-distance.js"), sq = [[0, 1], [1, 2], [2, 3], [3, 0]];
  near(potentials(4, sq, 0, 1)[0], 3 / 4); near(potentials(4, sq, 0, 2)[0], 1); near(fourPoint(4, sq, [0, 1, 2, 3]).gap, 0.5); near(fourPoint(5, [[0, 4], [1, 4], [2, 4], [3, 4]], [0, 1, 2, 3]).gap, 0); assert.equal(potentials(3, [[0, 1]], 0, 2), null); assert.equal(randomTree(() => 0.5).filter(Boolean).length, 19);
});
test("five birds: spectrum, growth, critical friction", async () => {
  const m = await import(B + "collective-synchronisation-operator-map.js"), z = m.eigen(m.oneWay); [[0, 0], [1.534, 0], [2, 0], [3.2328, -0.7926], [3.2328, 0.7926]].forEach(([a, b], i) => { near(z[i][0], a, 1e-3); near(z[i][1], b, 1e-3); });
  near(m.growth(z, 0), 0.2188, 1e-4); near(m.critical(z), 0.4408, 1e-4); near(m.growth(z, m.critical(z)), 0, 1e-9); for (const [, b] of m.eigen(m.mutual)) near(b, 0, 1e-6); near(m.growth(m.eigen(m.mutual), 0), 0, 1e-3);
  const th = [0.4, -0.2, 0.9, 0, 0.3], om = [0, 0, 0, 0, 0]; for (let i = 0; i < 500; i++) m.advance(th, om, m.mutual, 0, 0.01); near(om.reduce((a, b) => a + b), 0, 1e-10, "mutual attention keeps total spin");
});
test("nine arrows are round, five cannot be", async () => {
  const { M, moment, weights } = await import(B + "kinetic-phase-continuum-lean.js"), w = weights(1 / 36);
  near(w.rest, 4 / 9); near(w.axis, 1 / 9); near(moment(1 / 36, (x) => x * x), 1 / 3); near(moment(1 / 36, (x, y) => x * x * y * y), 1 / 9); assert.equal(moment(0, (x, y) => x * x * y * y), 0);
  for (let i = 0; i < 20; i++) near(M(1 / 36, i * 0.33), 1 / 3); near(M(0, 0), 1 / 3); near(M(0, Math.PI / 4), 1 / 6);
});
test("order from the table", async () => {
  const { table, probe, decode } = await import(B + "causal-gram.js"), P = [[0, 0, 0], [1, 1, 0], [0, 1, 2]], D = table(P); assert.deepEqual([D[0][1], D[0][2], D[1][2]], [0, -5, -3]); assert.deepEqual(probe(D, 0, 1), [-4, 6, -2]);
  let r = 11; const n = (m) => (r = (r * 7919 + 13) % 104729) % m; let tried = 0;
  for (let q = 0; q < 300; q++) { const E = Array.from({ length: 6 }, () => [n(9), n(9), n(5)]), d = table(E); if (d[0][1] < 0 || E[0][0] >= E[1][0]) continue; const o = decode(d, 0, 1); if (!o) continue; tried++; E.forEach((p, i) => E.forEach((s, j) => assert.equal(o[i][j], d[i][j] >= 0 && s[0] > p[0]))); } assert.ok(tried > 40);
  assert.equal(decode(table([[0, 0], [2, 2], [3, 3]]), 0, 1), null);
});
test("every g5 bench has the parts the kit needs", async () => {
  const ids = ["anisotropic-symplectic-friction", "curvature-triad-and-transform-crossover", "third-difference-jerk-principle", "continuum-core", "gl-gauge-theory", "isp-pure-init", "polymer-lean", "pure-init-physics-pack", "transverse-dag-theory", "signed-defect-daze-bridge", "after-the-proofs-derivative-and-non-tree-distance", "collective-synchronisation-operator-map", "kinetic-phase-continuum-lean", "causal-gram"];
  for (const id of ids) { const d = (await import(`${B}${id}.js`)).default; for (const k of ["draw", "read", "say"]) assert.equal(typeof d[k], "function", id); assert.ok(d.controls.length >= 2 && d.controls.length <= 5, id); assert.ok(!readFileSync(new URL(`${B}${id}.js`, import.meta.url), "utf8").includes("\u2014"), `${id}: em-dash`); }
});
