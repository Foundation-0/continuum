// Checks for the benches on lattices, polytopes, roundness and golden arithmetic.
// Expected numbers come from the studies' catalogue or from a separate search, not from the bench formulas.
import { test } from "node:test";
import assert from "node:assert/strict";
const B = (id) => import(`../site/assets/benches/${id}.js`), DEG = 180 / Math.PI;
const near = (a, b, tol, msg = "") => assert.ok(Math.abs(a - b) <= tol, `${msg} got ${a}, want ${b} ± ${tol}`);
const dot = (a, b) => a.reduce((s, x, i) => s + x * b[i], 0);
let seed = 5; const rnd = () => ((seed = (seed * 48271) % 2147483647) / 2147483647) - 0.5;

test("every bench has the expected shape", async () => {
  for (const id of ["leech-niven-covering-defect", "leech-unconditional-pi-defect", "h4-600cell-isotropy-audit", "gale-tight-frame-pfaffian-plucker", "quasicrystal-scale-invariants", "k-collar-orthoplex-sos", "arithmetic-places-and-pi-unit", "galactic-shadow-duality", "pi-packing-covering-dichotomy", "coxeter-pi-dichotomy-nonade", "lattice-isotropy-upgrade", "trig-creal", "phi-keystone", "phi-keystone-continuum", "trace-one-gram-moment-envelope", "hadamard-copy-tensor-contract"]) {
    const d = (await B(id)).default; for (const k of ["draw", "say", "read"]) assert.equal(typeof d[k], "function", `${id}.${k}`); assert.ok(d.controls.length >= 2, id); }
});
test("Leech shell: the 45° hole has 46 contacts, the emptiest direction 552 at arccos √(3/8)", async () => {
  const m = await B("leech-niven-covering-defect"); const a = m.nearest(m.DEEP), b = m.nearest(m.LONELY);
  near(a.angle * DEG, 45, 1e-9); assert.equal(a.count, 46); near(b.angle * DEG, 52.2388, 1e-4); assert.equal(b.count, 552);
  for (let i = 0; i < 12; i++) { const x = Array.from({ length: 24 }, rnd), n = Math.hypot(...x); assert.ok(m.nearest(x.map((v) => v / n)).angle < b.angle); }
});
test("Leech shell: round through power 11, not at 12; kinship counts 1, 4600, 47104, 93150", async () => {
  const m = await B("leech-unconditional-pi-defect"), g = await B("_g3"), c = m.kinship(777).c; assert.deepEqual([c[32], c[16], c[8], 2 * c[0]], [1, 4600, 47104, 93150]);
  const p = g.unit(Array.from({ length: 24 }, rnd)), q = g.square(Array.from({ length: 24 }, rnd), p), [P, Q] = [p, q].map((v) => g.project(g.leechHalf(), v, new Float64Array(98280)));
  for (const d of [2, 6, 10]) for (const f of [0, 0.7, 2]) near(m.roundness(m.moments(P, Q, d), f), 1, 1e-9, `power ${d}`);
  assert.ok([0, 0.7, 2].some((f) => Math.abs(m.roundness(m.moments(P, Q, 12), f) - 1) > 1e-5));
});
test("600-cell families: counts, and the three recipes cancel exactly the stated powers", async () => {
  const m = await B("h4-600cell-isotropy-audit"); assert.deepEqual([m.corners, m.edges, m.faces].map((x) => x.length), [12, 30, 20]);
  const worst = (d, w) => Math.max(...m.corners.concat(m.edges, m.faces).map((n) => Math.abs(m.bias(n, d, w) - 1)));
  for (const w of [[25, 32, 0], [25, 0, 27]]) { assert.ok(worst(6, w) < 1e-12 && worst(8, w) < 1e-12); assert.ok(worst(10, w) > 1e-3); }
  assert.ok(worst(10, [625, 512, 243]) < 1e-12); assert.ok(worst(12, [625, 512, 243]) > 1e-3); near(1 + worst(6, [1, 0, 0]), 1.212, 0.003);
});
test("six areas always walk back to zero; imbalance matches the source example", async () => {
  const m = await B("gale-tight-frame-pfaffian-plucker"), sum = (x) => x.reduce((a, b) => a + b, 0);
  for (let i = 0; i < 200; i++) { const A = Array.from({ length: 4 }, () => [Math.round(rnd() * 40), Math.round(rnd() * 40)]); assert.equal(sum(m.steps(m.areas(A))), 0); }
  assert.equal(sum(m.steps([1, 0, 0, 0, 0, 1])), 1); assert.equal(m.balance([[1, 0], [0, 2]]).gap, 9);
});
test("trace map: conserved number, escape and word lengths", async () => {
  const m = await B("quasicrystal-scale-invariants"); let p = m.start(1, 0); assert.deepEqual(p, [1, 1, -1]); for (let i = 0; i < 50; i++) { assert.equal(m.kept(p), 0); p = m.next(p); }
  assert.equal(m.kept(m.start(5, 3)), 9); assert.deepEqual(m.next(m.start(5, 0)), [5, 23, 110]); assert.ok(m.doomed(m.start(5, 0))); assert.deepEqual([0, 1, 2, 3, 4, 5, 6, 7, 8, 9].map((n) => m.word(n).length), [1, 2, 3, 5, 8, 13, 21, 34, 55, 89]); assert.equal(m.word(4), "10110101");
  const s = m.surface(0.16); for (let i = 0; i < s.pos.length; i += 3003) near(m.kept([s.pos[i], s.pos[i + 1], s.pos[i + 2]]), 0.16, 0.05);
});
test("the landscape touches zero at (±1, ±1) and splits into three squares after multiplying", async () => {
  const m = await B("k-collar-orthoplex-sos"); for (const x of [1, -1]) for (const y of [1, -1]) assert.equal(m.M(x, y), 0); assert.equal(m.M(0, 3), 1);
  for (let i = 0; i < 100; i++) { const x = rnd() * 4, y = rnd() * 4; assert.ok(m.M(x, y) >= 0); near(m.squares(x, y).reduce((a, b) => a + b), (x * x + y * y) * m.M(x, y), 1e-9); }
});
test("digits: base π agrees with the certified strings, base φ ends", async () => {
  const m = await B("arithmetic-places-and-pi-unit"), PHI = (1 + Math.sqrt(5)) / 2; for (const [x, t] of Object.entries(m.CERTIFIED)) assert.equal(m.written(m.digits(+x, Math.PI, 20), false).slice(0, -1), t.slice(0, 21));
  for (const [x, t] of [[2, "10.01"], [3, "100.01"], [4, "101.01"], [5, "1000.1001"], [6, "1010.0001"], [7, "10000.0001"]]) assert.equal(m.written(m.digits(x, PHI, 22), true), t); assert.equal(m.written(m.digits(20, 10, 22), true), "20");
});
test("crossover: 165 looks right at 256, fails at 257 to 279, settles at 280", async () => {
  const m = await B("galactic-shadow-duality"); assert.deepEqual([256, 257, 279, 280].map(m.T), [63562, 155414, 156354, 156358]); assert.equal(m.verdict(256), 165);
  for (let n = 257; n < 280; n++) assert.equal(m.verdict(n), 0); for (const n of [280, 400, 5000]) assert.equal(m.verdict(n), 280);
});
test("solids: neighbour angles, widest gaps, and which hands come home", async () => {
  const m = await B("pi-packing-covering-dichotomy"), { closes } = await B("_g3"), want = { tetrahedron: [-1 / 3, 70.5288, 0, 0], octahedron: [0, 54.7356, 4, 0], cube: [1 / 3, 54.7356, 0, 0], icosahedron: [1 / Math.sqrt(5), 37.377, 0, 0], dodecahedron: [Math.sqrt(5) / 3, 37.377, 0, 0], cuboctahedron: [0.5, 45, 6, 8] };
  for (const [k, [c, gap, a, b]] of Object.entries(want)) { const A = m.angles(m.SHAPES[k]); near(Math.cos(A.near), c, 1e-9, k); near(A.gap * DEG, gap, 1e-3, k); assert.deepEqual([closes(A.near), closes(A.gap)], [a, b], k); }
});
test("mirror patterns: arrow counts, seven closing gaps, and gaps confirmed by search", async () => {
  const m = await B("coxeter-pi-dichotomy-nonade"), { closes } = await B("_g3"), count = { A3: 12, B3: 18, D4: 24, E6: 72, E7: 126, E8: 240, F4: 48, H3: 30, H4: 120 };
  for (const [k, n] of Object.entries(count)) assert.equal(m.arrows(k[0], +k[1]).V.length, n, k);
  const yes = []; for (const [t, a, b] of [["A", 3, 24], ["B", 3, 24], ["D", 4, 24], ["E", 6, 8], ["F", 4, 4], ["H", 3, 4]]) for (let n = a; n <= b; n++) if (closes(m.gapAngle(t, n))) yes.push(t + n); assert.deepEqual(yes.sort(), ["A3", "A7", "B4", "B8", "D4", "D8", "E8"]);
  for (const [t, n] of [["B", 3], ["H", 3], ["F", 4]]) { const { V } = m.arrows(t, n); let best = 1; for (let k = 0; k < 40; k++) { let x = Array.from({ length: n }, rnd); for (let i = 0; i < 250; i++) { const l = Math.hypot(...x); x = x.map((v) => v / l); let c = -1, w = null; for (const v of V) { const d = dot(v, x); if (d > c) { c = d; w = v; } } best = Math.min(best, c); x = x.map((v, j) => v - 0.2 * 0.97 ** i * w[j]); } } near(Math.acos(best), m.gapAngle(t, n), 0.01, t + n); }
});
test("springs: summed stiffness, and only n = 4 has no grain", async () => {
  const m = await B("lattice-isotropy-upgrade"); for (let n = 3; n <= 8; n++) { const V = m.springs(n), u = Array.from({ length: n }, rnd); assert.equal(V.length, 2 * n * (n - 1)); near(m.stiffness(V, u), m.formula(u), 1e-9); assert.equal(m.stiffness(V, V[0].map((_, i) => +!i)), 4 * n - 4); }
  near(m.stiffness(m.springs(3), [1, 1, 1].map((x) => x / Math.sqrt(3))), 32 / 3, 1e-9);
});
test("the walker: exact ledger for 1/3, and only special fractions come home", async () => {
  const m = await B("trig-creal"); assert.deepEqual(m.chain(1, 3, 4).slice(1).map((x) => x.map(Number)), [[2, 3], [-14, 9], [-46, 27], [34, 81]]);
  for (const [p, q, n] of [[0, 5, 4], [1, 2, 6], [-3, 6, 3], [-1, 1, 2], [1, 3, 0], [3, 5, 0], [7, 8, 0], [5, 12, 0]]) assert.equal(m.home(m.chain(p, q, 120)), n, `${p}/${q}`);
});
test("one equation: carry and fourth powers both vanish at φ; sixth powers do not", async () => {
  const m = await B("phi-keystone"), P = (1 + Math.sqrt(5)) / 2, S = 1 + Math.SQRT2; near(m.carry(P), 0, 1e-12); assert.ok(m.carry(S) > 0.5); near(m.axisError(S), 1 / 20, 1e-12); near(m.roundness(m.twelve(S), [1, 0, 0], 4) / 5 - 1 / 5, 1 / 20, 1e-12);
  for (const n of [[1, 0, 0], [0.6, 0.8, 0], [0.48, 0.6, 0.64]]) near(m.roundness(m.twelve(P), n, 4), 1, 1e-12); near(m.roundness(m.twelve(P), [1, 0, 0], 6) / 7, 2 / 15, 1e-12);
});
test("tournament: stated winners and values", async () => {
  const m = await B("phi-keystone-continuum"), who = (a, N) => m.winners(a, N).map((i) => m.RIVALS[i][0]).join();
  assert.deepEqual([8, 16, 64, 128, 256].map((N) => who("seeds", N)), ["φ", "φ", "e", "√2,1+√2", "plastic"]); assert.equal(who("ball"), "φ"); assert.equal(who("levels"), "π");
  [2 - 2 / Math.sqrt(5), 0.367998, 0.476811, 1.05719, 0.585786, 1.038274].forEach((v, i) => near(m.score("ball", i), v, 2e-6)); near(m.score("seeds", 2, 64), 0.01299, 1e-5);
  const V = m.twelve(m.RIVALS[1][1]); let d = 9; for (let i = 0; i < 12; i++) for (let j = 0; j < i; j++) d = Math.min(d, 2 - 2 * dot(V[i], V[j])); near(d, m.score("ball", 1), 1e-12);
});
test("balance points: 5, 1, 3; the axis law; shares stay inside the horn", async () => {
  const m = await B("trace-one-gram-moment-envelope"); for (const [q, n] of [[0.3, 5], [0.7, 5], [0.98, 5], [1, 1], [1.02, 3], [1.9, 3]]) assert.equal(m.balancePoints(q).length, n, `q = ${q}`);
  for (const x of m.balancePoints(0.7)) { const { E, F } = m.spread(x, 0.7), [a, b] = m.edge(E); assert.ok(F > a - 1e-9 && F < b + 1e-9); if (Math.hypot(x[0], x[2]) < 1e-9) { const w = x[1] / Math.SQRT2; near((72 * w ** 2 * (1 - w) ** 4) / (1 + 2 * w * w) ** 3, 0.49, 1e-9); near(Math.min(F - a, b - F), 0, 1e-9); } }
  const { E, F } = m.spread([0, Math.SQRT2 / 4, 0], 1); near(E, 1 / 3, 1e-12); near(F, 1 / 27, 1e-12); near(m.kindLine(2 / 9, 0), 0, 1e-12);
});
test("test price by power, and six honest pieces rebuild the squared table", async () => {
  const m = await B("hadamard-copy-tensor-contract"); assert.deepEqual([1, 2, 3].map(m.price), [-1, 9, 35]); assert.deepEqual(m.TABLE.map((r, i) => r[i]), [1, 3, 1, 2, 2]);
  m.TABLE.forEach((r, i) => r.forEach((v, j) => assert.equal(m.PIECES.reduce((a, P) => a + P[i][j], 0), v * v))); assert.ok(m.PIECES.flat(2).every((x) => x >= 0));
});
