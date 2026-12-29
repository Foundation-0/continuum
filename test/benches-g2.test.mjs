// The benches' formulas against numbers stated by the studies.
import test from "node:test";
import assert from "node:assert/strict";
const at = (id) => import(`../site/assets/benches/${id}.js`);
const near = (a, b, e = 1e-9) => assert.ok(Math.abs(a - b) <= e, `${a} is not ${b}`), all = (a, b, e) => { assert.equal(a.length, b.length); a.forEach((x, i) => near(x, b[i], e)); };
const IDS = ["thomson-schur-resistance-gram", "schur-omitted-gauge-invariance", "schur-green-information-bessel", "brownian-tap-schur-tripod", "schur-hagedorn-cutoff-counterterm", "gain-realizability-hagedorn-tail", "hagedorn-free-field-units", "taylor-tower-ad-schur-inertia", "exact-bareiss-diagdom-psd", "hermitian-descartes-abstain", "wall-breaker-adelic", "schur-steklov-galois", "kahler-schur-ptkrein", "kirchhoff-schur-foster", "industrial-operators"];

test("every bench has the shape the kit expects", async () => {
  for (const id of IDS) { const { default: d } = await at(id); assert.equal(typeof d.draw, "function"); assert.equal(typeof d.say, "function"); assert.equal(typeof d.read, "function"); assert.ok(d.controls.length >= 2 && d.controls.length <= 5, id); }
});
test("bridge: currents, resistance and the loop's heat", async () => {
  const { bridge, heat, LOOP, points } = await at(IDS[0]), q = bridge(); near(q.R, 203 / 907); all(q.i, [406, -501, -105, -105, 396].map((x) => x / 907)); near(q.loop, 1 / 2 + 1 / 3 + 1 / 11);
  for (const x of [-0.6, 0.25, 0.7]) near(heat(q.i.map((i, e) => i + x * LOOP[e])), 203 / 907 + x * x * (1 / 2 + 1 / 3 + 1 / 11));
  const p = points(q.K); near(p[0].reduce((a, x, k) => a + (x - p[1][k]) ** 2, 0), 203 / 907);
});
test("omitted cause: slope 3/2 and excess 3/2, and the dots really obey them", async () => {
  const m = await at(IDS[1]), s = { b: 1, gamma: 1 }; near(m.biasedSlope(s), 1.5); near(m.excess(s), 1.5); near(m.excess({ b: 0, gamma: 1 }), 2); assert.equal(m.excess({ b: 1, gamma: 0 }), 0);
  const f = m.fit(m.cloud(m.disc(), s)); near(f.slope, 1.5, 1e-9); near(f.mse, 1.5, 1e-9);
});
test("slack decides both determinants", async () => {
  const m = await at(IDS[2]); for (const [v, H] of [[[0.5, 0.2], 1], [[1, 0], 0.7], [[0.4, -0.3], 0.9]]) { const s = m.slack(v, H); near(m.det3(m.bordered(v, H)), s / 3); near(m.det2(m.pivot(v, H)), s / (3 * H)); } near(m.slack([Math.SQRT1_2, 0], 1), 0);
});
test("chain taps at 1, 2, 4 and the walkers' table", async () => {
  const m = await at(IDS[3]), { invert, random } = await at("_g2"); assert.deepEqual(m.chain([1, 2, 4]), [[2, -1, 0], [-1, 1.5, -0.5], [0, -0.5, 0.5]]); invert(m.chain([1, 2, 4])).forEach((r, i) => all(r, [[1, 1, 1], [1, 2, 2], [1, 2, 4]][i]));
  const r = random(7), paths = Array.from({ length: 4000 }, () => m.walk(r)); m.covariance(paths, [1, 2, 4]).flat().forEach((x, i) => near(x, [1, 1, 1, 1, 2, 2, 1, 2, 4][i], 0.35));
});
test("critical heat", async () => { const { zOf, Y_H } = await at(IDS[4]); near(Y_H, 0.267949, 1e-6); near(zOf(Y_H), 1, 1e-12); near(Y_H * (2 + Math.sqrt(3)), 1, 1e-12); assert.ok(zOf(0.25) < 1 && zOf(0.28) > 1); });
test("the bridge becomes the triangle 24, 36, 167", async () => {
  const m = await at(IDS[5]), rho = 191 / 203, G = 27889 / 38773, c = m.triangle(rho, G); near(c.st * 167, 24, 1e-9); near(c.sm * 167, 36, 1e-9); assert.equal(m.squareFraction(191 * 27889, 203 * 38773), true); assert.equal(m.squareFraction(1, 2), false);
  for (const [r, g] of [[rho, G], [0.8, 0.5], [2, 0.3]]) { near(m.measure(m.triangle(r, g)).rho, r); for (const t of [0.5, 3, 9]) near(m.measure(m.triangle(r, g), t).saved, m.gain(g, t)); } assert.ok(m.triangle(0.45, 0.75).st < 0 && m.triangle(2, 0.75).sm < 0);
});
test("critical roots and the one-vector mirror", async () => {
  const m = await at(IDS[6]); for (const [r, y] of [[[6, 1, 4], 0.267949], [[2, 1, 0], Math.SQRT2 - 1], [[3, 1, 0], (3 - Math.sqrt(5)) / 2], [[2, 3, 3], 0.311108], [[0, 0, 1], 0.482998]]) near(m.critical(...r), y, 1e-6);
  for (let s = 0; s <= 6; s++) for (let v = 0; v <= 6; v++) for (let f = 0; f <= 6; f++) { assert.equal(m.palindrome(s, v, f), v === 1); near(m.zOf(0.3, s, v, f) + m.zOf(1 / 0.3, s, v, f), 2 * v, 1e-9); }
  const z = m.roots(m.coeffs(6, 1, 4)); assert.ok(z.some(([x, y]) => Math.hypot(x - 2 + Math.sqrt(3), y) < 1e-9) && z.some(([x, y]) => Math.hypot(x - 2 - Math.sqrt(3), y) < 1e-9));
});
test("three-part numbers: saddle, bowl and flat valley", async () => {
  const { jet, guess } = await at(IDS[7]); assert.equal(jet([3, 5, 7], [1, 1], [-5, 3])[2], -12); assert.deepEqual(jet([3, 5, 7], [1, 1], [-5, 3]), [20, -8, -12]); assert.equal(jet([4, 2, 3], [0, 0], [-2, 4])[2], 32); near(jet([1, 2, 4], [0.3, 0.4], [-2, 1])[2], 0);
  near(guess([3, 5, 7], [0.3, 0.4], [-5, 3], 1e-3), -24, 1e-6); assert.ok(Math.abs(guess([3, 5, 7], [0.3, 0.4], [-5, 3], 1e-9) + 24) > 1);
});
test("leftover, zones and the exact rewrite", async () => {
  const m = await at(IDS[8]); assert.deepEqual([[4, 2, 5], [2, 3, 4], [1, 2, 1]].map(([a, b, c]) => [m.leftover({ a, b, c }), m.zone({ a, b, c })]), [[16, "glance"], [-1, "saddle"], [-3, "saddle"]]); assert.equal(m.zone({ a: 1, b: 2, c: 5 }), "exact");
  assert.equal(m.Q({ a: 1, b: 2, c: 1 }, 1, -1), -2); const q = { a: 2, b: 3, c: 4 }; assert.equal(m.Q(q, -3, 2), -2); const [x, y] = m.squares(q, 5, -3); assert.equal(x + y, 2 * m.Q(q, 5, -3));
});
test("the sliver at 2⁻⁵⁴", async () => {
  const m = await at(IDS[9]); assert.deepEqual(m.exactDet(54), [1n, 450359962737049600n]); assert.deepEqual(m.stored(54), [1, 1]); assert.equal(m.storedDet(54)[0], 0n); assert.equal(m.verdict(m.storedDet(54)), "no verdict"); assert.equal(m.verdict(m.exactDet(54)), "positive"); assert.deepEqual(m.storedDet(50), m.exactDet(50)); assert.ok(m.storedDet(53)[0] > 0n);
});
test("star against triangle", async () => {
  const m = await at(IDS[10]), r2 = Math.SQRT2; all(m.star([1, 0, 0], 3).I, [6 - 4 * r2, 2 * r2 - 3, 2 * r2 - 3], 1e-12); all(m.star([1, -1, 0], 3).I, [1, -1, 0], 1e-12); all(m.triangle([1, -1, 0], [0.2, 0.3, 0.5], 3).I, [1.3, -1.1, -0.2]);
  for (const V of [[1, 0, 0], [0.3, -0.8, 0.6]]) all(m.triangle(V, m.BEST[2], 2).I, m.star(V, 2).I); near(m.mismatch(m.BEST[3], 3), m.FLOOR, 1e-9);
  for (const G of [m.BEST[3], [0.1, 0.4, 0.2], [0.5, 0, 0.3]]) { const e = m.errors(G, 3); near(4 * e[1] + e[2] + e[3], 14 - 10 * r2, 1e-9); } // the study's certificate: everything about the triangle cancels
  let best = 9; for (let a = 0; a <= 0.6; a += 0.02) for (let b = 0; b <= 0.6; b += 0.02) for (let c = 0; c <= 0.6; c += 0.02) best = Math.min(best, m.mismatch([a, b, c], 3)); assert.ok(best >= m.FLOOR - 1e-12);
});
test("rings of 8 and 12 come out clean", async () => {
  const m = await at(IDS[11]), row = (M) => Array.from({ length: M }, (_, k) => m.fraction(m.reduced(M, k))); assert.deepEqual(row(4), ["19/5", "4/5", "2/5", "4/5"]); assert.deepEqual(row(6), ["109/21", "8/7", "8/21", "2/7", "8/21", "8/7"]);
  const Ms = Array.from({ length: 12 }, (_, i) => i + 1); assert.deepEqual(Ms.filter(m.allBefore).map((M) => 2 * M), [2, 4, 6]); assert.deepEqual(Ms.filter(m.allAfter).map((M) => 2 * M), [2, 4, 6, 8, 12]);
  for (const M of Ms) near(Array.from({ length: M }, (_, i) => M * m.link(M, 2 * i + 1)).reduce((a, b) => a + b, 0), M * M, 1e-8);
});
test("gain and loss: merged mode, conserved ruler", async () => {
  const m = await at(IDS[12]); assert.deepEqual(m.modes(3, 5), [4, 0]); assert.deepEqual(m.modes(4, 4), [0, 0]); assert.deepEqual(m.modes(5, 3), [0, 4]);
  for (const [g, k] of [[3, 5], [4, 4], [5, 3]]) { near(m.ruler(g, k, [[0, 1], [1, 0]]), 2 * (k - g)); for (const t of [0.2, 0.7]) near(m.ruler(g, k, m.evolve(g, k, [[1, 0], [0, 0]], t)), k, 1e-8); } const v = [[0.3, 0.7], [-1, 0.2]]; near(Math.max(...m.applyH(4, 4, m.applyH(4, 4, v)).flat().map(Math.abs)), 0, 1e-12);
});
test("solids: resistances, tree counts and the fixed sum", async () => {
  const m = await at(IDS[13]); for (const [name, n, e, R, trees] of [["tetrahedron", 4, 6, 1 / 2, 16], ["cube", 8, 12, 7 / 12, 384], ["octahedron", 6, 12, 5 / 12, 384], ["dodecahedron", 20, 30, 19 / 30, 5184000], ["icosahedron", 12, 30, 11 / 30, 5184000]]) {
    const { points, edges } = m.solid(name), w = edges.map(() => 1); assert.deepEqual([points.length, edges.length], [n, e]); m.shares(n, edges, w).forEach((x) => near(x, R)); near(m.treeCount(n, edges), trees, 1e-4); near(m.shares(n, edges, w.map((_, i) => 1 + (i % 5))).reduce((a, b) => a + b, 0), n - 1); assert.equal(new Set(m.wilson(n, edges, w)).size, n - 1); }
});
test("layer turns", async () => { const { strength, chain, GOLDEN } = await at(IDS[14]); assert.equal(strength(90), 1); assert.ok(strength(67) > 0.073 && strength(67) < 0.074); assert.ok(strength(GOLDEN) > 0.057 && strength(GOLDEN) < 0.059); near(GOLDEN, 68.754, 1e-3); near(strength(5), 0); near(Math.hypot(...chain(67)[18]) / 18, strength(67)); });
