// The live benches of this group, checked against numbers recorded by the studies themselves.
import { test } from "node:test";
import assert from "node:assert/strict";
const B = "../site/assets/benches/", near = (a, b, tol) => assert.ok(Math.abs(a - b) <= tol, `${a} is not within ${tol} of ${b}`);
const [kit, cliff, guard, boxes, heat, chem, valley, boot, data, pulse, tri, sand, sign, turing, ortho] = await Promise.all(["_g4", "binary64-cliff-atlas", "binary64-cliff-atlas-w2", "exact-box-krawczyk-compiler", "exact-torax-transport-boxes", "crnt-three-equilibrium-descartes-certs", "yangmills_massgap_tunneling_bootstrap", "quantum_bootstrap", "continuum-all-datasets-wave", "continuum-pulsed-waves-lab", "continuum-boundary-leakage", "periodic-table-invariants", "wilkinson-sign-flip-cliffs", "krawczyk-matrix-diffusion-certificates", "yangmills_orthogonal_bootstrap"].map((f) => import(`${B}${f}.js`)));

test("sign cliffs: the recorded cases give the recorded wrong pivots", () => {
  const cases = [[19, 1024, 948126237341157n, 2 ** 33, -1n, 1.4551915228366852e-11], [19, 32768, 948126237341157n, 2 ** 23, -1n, 1.49e-8], [7, 67108864, 2573485501354569n, 2, -1n, 0.25], [3, 1024, 3002399751580331n, 2 ** 32, 1n, -1.164e-10]];
  for (const [a, b, C, D, N, pivot] of cases) { assert.equal(cliff.exactN(a, b, C, D), N); near(cliff.lastPivot(a, b, C, D), pivot, Math.abs(pivot) * 0.003); }
  assert.ok(cliff.field(19, 33).some((d) => d.lie && d.b === 1024 && d.N === -1n)); assert.equal(cliff.field(19, 28).filter((d) => d.lie).length, 0);
});
test("guard: recorded tables fool Cholesky, never the guard", () => {
  const bad = guard.unpack([3940649741065707, 3940649606834421, 3940649741064811, 3940649741052253, 3940649606846947, 3940649741065707, 3940649606846947, 3940649741053149, 3940649606834421, 3940649741064811]), good = guard.unpack([2814749834221229, 2814749699992531, 2814749834220557, 2814749834213483, 2814749699999573, 2814749834221229, 2814749699999573, 2814749834214155, 2814749699992531, 2814749834220557]);
  const quarter = (A) => A.map((r) => r.map((x) => Number(x) / 4)); near(kit.cholesky(quarter(bad)).last, 0.1202, 1e-4); near(kit.cholesky(quarter(good)).last, -0.0951, 1e-4);
  assert.deepEqual([bad, good].map((A) => { const j = guard.judge(A); return [j.truth, j.guard, j.votes[0], j.exactUsed]; }), [[false, false, true, true], [true, true, false, true]]);
  let seed = 7; const rnd = () => (seed = (seed * 16807) % 2147483647) / 2147483647;
  for (let i = 0; i < 1500; i++) { const m = guard.sample(53, (i % 3 ? 0.2 : 1.9) * (rnd() - 0.5), rnd), j = guard.judge(m.big); assert.equal(j.guard, j.truth); assert.ok(m.big.flat().every((x) => x < 2n ** 53n)); if (Math.abs(m.delta) > 1e-6) assert.equal(j.truth, m.delta > 0); }
});
test("boxes: grid minima match, both discs are caught", () => {
  [[16, 0.0035487], [32, 0.0011369], [64, 0.00002829]].forEach(([n, v]) => near(boxes.gridMin(n, [boxes.DISCS[0]]), v, v * 1e-3));
  assert.equal(boxes.test(43 / 128, 73 / 128), -1 / 262144); const b = boxes.boxes(); assert.ok(b.some((x) => x.kind === "imaginary")); near(b.reduce((t, x) => t + (x.x1 - x.x0) * (x.y1 - x.y0), 0), 1, 1e-12);
});
test("heat steps: spike fails, samples pass, safe step tames it", () => {
  near(heat.size(0, 0.75), 1.11136, 1e-5); near(heat.sampled(0.75), 0.90787, 1e-5); near(heat.lowest(0, heat.SAFE), -0.0394, 1e-4); assert.ok(heat.sampled(heat.SAFE) < 31 / 32 && heat.size(0, heat.SAFE) < 31 / 32);
});
test("chemical switch: exact count holds, the decimal chain drops to one", () => {
  assert.equal(chem.disc(chem.cubic(1n)), 4n); assert.equal(chem.disc(chem.cubic(10n ** 8n)), 10000000200000001n); assert.equal(chem.exactCount(10n ** 8n), 3);
  for (let p = 0; p < 8; p++) assert.equal(chem.floatCount(10 ** p), 3); assert.equal(chem.floatCount(1e8), 1); near(chem.disc(chem.cubic(10n ** 8n).map(Number), Number), -9.22e18, 1e16);
});
test("valleys: both levels fall in the certified windows", () => {
  const a = valley.level(0, 0).E, b = valley.level(1, 0).E; assert.ok(a >= 1.1081659965 && a <= 1.108224076); assert.ok(b >= 2.3767983456 && b <= 2.378677775); assert.ok(b - a > 1.2685742696 && b - a < 1.2705117785);
});
test("bootstrap: the true energy survives, depth two is the simple bound", () => {
  assert.equal(boot.firstFail(1.39235164, 0.30581365, 1, 1, 10), boot.NEVER); assert.ok(boot.firstFail(1.3, 0.3, 1, 1) <= 8); assert.ok(boot.firstFail(0.9, 0.24, 1, 1) <= 4);
  for (const [e, m] of [[1, 0.33], [1, 0.34], [0.5, 0.19], [0.5, 0.2]]) assert.equal(boot.firstFail(e, m, 1, 1, 2) === boot.NEVER, 3 * m * m + 2 * m <= e);
  assert.equal(boot.firstFail(1.713, 1.2172, -2, 1, 10), boot.NEVER); assert.deepEqual(boot.moments(1, 0.5, 1, 1e-300, 1), [1, 0.5]);
});
test("shuffle test: recorded coefficients give the recorded score", () => {
  near(data.ratio([38656, 18426, 11840, 5533]), 0.3415, 5e-5); assert.deepEqual(data.lags([[1], [1], [1], [1]], [0, 1, 2, 3]), [16, 9, 4, 1]); assert.deepEqual([...data.mix(20)].sort((a, b) => a - b), Array.from({ length: 20 }, (_, i) => i));
});
test("pulses: whitening rests at 1 − a, palindromes cancel, order matters", () => {
  let l = 10; for (let i = 0; i < 80; i++) l = pulse.whitenPulse(l, 0.15); near(l, 0.85, 1e-12); assert.ok(pulse.gap(pulse.run("STS"), pulse.run("STS")) === 0); assert.ok(pulse.gap(pulse.run("ST"), pulse.run("TS")) > 0.5); assert.ok(pulse.gap(pulse.run("WT"), pulse.run("TW")) < 1e-9);
  const M = pulse.run("W".repeat(60)), v = kit.jacobi(M.map((r) => M.map((q) => r[0] * q[0] + r[1] * q[1] + r[2] * q[2]))).values; v.forEach((x) => near(x, 0.85, 1e-6));
});
test("three colours: all 192 colourings at size 3 split 108, 72, 12", () => {
  const pts = []; for (let i = 0; i < 4; i++) for (let j = 0; i + j < 4; j++) pts.push([i, j, tri.allowed(i, j, 3)]); const seen = {}; let col = tri.blank(3, (ok) => ok[0]);
  (function go(k) { if (k === pts.length) { const c = tri.tally(col, 3); seen[c] = (seen[c] || 0) + 1; assert.ok(tri.beams(col, 3).some((b) => b.stops)); return; } const [i, j, ok] = pts[k]; for (const v of ok) { col[i][j] = v; go(k + 1); } })(0);
  assert.deepEqual(seen, { 1: 108, 3: 72, 5: 12 }); assert.equal(tri.tally([[0, 2, 2], [2, 2], [1]], 2), 0);
});
test("sand drawings: loops equal the common divisor, one mirror changes them", () => {
  for (let m = 1; m <= 8; m++) for (let n = 1; n <= 8; n++) { let g = Math.min(m, n); while (m % g || n % g) g--; assert.equal(sand.loops(m, n).length, g); }
  const wall = new Map([["2,1", "v"]]); assert.equal(sand.loops(2, 2, wall).length, 1); assert.equal(sand.loops(2, 3, wall).length, 2);
});
test("row orders: right at 2^-30, split at 2^-52, all wrong at 2^-56", () => {
  const ok = (p) => sign.ringVerdicts(p).map((v) => v.ok); assert.ok(ok(30).every((v) => !v)); assert.ok(ok(56).every(Boolean)); const at = sign.ringVerdicts(52); assert.ok(at[0].ok && !at[1].ok); near(at[0].last, 5.55e-17, 1e-19);
});
test("stripes: tipping ratio, growing bands and the peak", () => {
  near(turing.CRITICAL, 3.3229, 1e-4); const band = (kind, rho) => turing.band(turing.spread({ kind, rho })); assert.equal(band("rho", 3.3), null); assert.ok(band("rho", 10 / 3));
  [[band("rho", 4), 0.25, 1], [band("sym"), 2 / 3, 2], [band("skew"), 0.4, 2]].forEach(([b, x, y]) => { near(b[0], x, 1e-12); near(b[1], y, 1e-12); }); near(turing.growth(0.5381, turing.spread({ kind: "rho", rho: 4 })), 0.139, 1e-4);
});
test("rulers: plain powers fail at 38 shapes, Hermite shapes are fully distinct", () => {
  assert.ok(ortho.rawTest(37).ok && !ortho.rawTest(38).ok); const G = ortho.alike(ortho.blend(40, 1)); assert.ok(G.every((r, i) => r.every((v, j) => v === +(i === j)))); assert.ok(kit.cholesky(G).ok);
  near(ortho.alike(ortho.blend(12, 0))[0][2], 1 / Math.sqrt(3), 1e-12);
});
