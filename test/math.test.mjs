// The numbers the journey shows, checked against facts that do not come from the code.
import { test } from "node:test";
import assert from "node:assert/strict";
import { aliasOf, cell600, e8, golay, leech, penrose, split5, eliminate, flow, visibility, slitIntensity, syncThreshold, TURING, growth, cliffPatch, survives, islandWindow, PHI } from "../site/assets/math.js";
import { phaseRGB } from "../site/assets/color.js";

const near = (a, b, e = 1e-9) => assert.ok(Math.abs(a - b) <= e, `${a} is not ${b}`);
const dot = (a, b) => a.reduce((s, x, i) => s + x * b[i], 0);

test("a ripple and its impostor agree at every knot", () => {
  for (const N of [5, 8, 12, 15, 24]) for (const k of [7, 4, -2, 11]) {
    const a = aliasOf(k, N); assert.ok(Math.abs(a) <= N / 2);
    for (let j = 0; j < N; j++) near(Math.cos((2 * Math.PI * k * j) / N), Math.cos((2 * Math.PI * a * j) / N), 1e-9);
  }
  assert.equal(aliasOf(7, 15), 7); assert.equal(aliasOf(7, 12), -5);
});

test("the 600-cell has 120 equal corners and 720 edges, with neighbours 36 degrees apart", () => {
  const { V, E } = cell600(); assert.equal(V.length, 120); assert.equal(E.length, 720);
  const degree = new Array(120).fill(0); for (const [a, b] of E) { degree[a]++; degree[b]++; near(dot(V[a], V[b]) / dot(V[a], V[a]), PHI / 2); }
  assert.ok(degree.every((d) => d === 12));
});

test("E8 has 240 arrows and 6,720 edges", () => { const { V, E } = e8(); assert.equal(V.length, 240); assert.equal(E.length, 6720); });

test("the Golay code and the 196,560 shortest Leech arrows", () => {
  const weight = {}; for (const w of golay().words) { let n = 0; for (let x = w; x; x &= x - 1) n++; weight[n] = (weight[n] || 0) + 1; }
  assert.deepEqual(weight, { 0: 1, 8: 759, 12: 2576, 16: 759, 24: 1 });
  const { data, n } = leech(); assert.equal(n, 196560);
  const first = data.subarray(0, 24), seen = {};
  for (let i = 0; i < n; i++) { const v = data.subarray(24 * i, 24 * i + 24); let s = 0, q = 0; for (let j = 0; j < 24; j++) { s += v[j] * v[j]; q += v[j] * first[j]; } assert.equal(s, 32); seen[q] = (seen[q] || 0) + 1; }
  assert.deepEqual(seen, { "-32": 1, "-16": 4600, "-8": 47104, 0: 93150, 8: 47104, 16: 4600, 32: 1 });
});

test("the Penrose tiling is a closed patch of rhombs, and its hidden side is four pentagons", () => {
  for (const reach of [6.4, 7]) { // a reach that is not whole must give the same kind of tiling
    const T = penrose([0.35, 0.21, 0.16, 0.1, 0.18], reach);
    assert.equal(T.corners.length - T.edges.length + T.tiles, 1);
    for (const [m, n] of T.edges) { const p = split5(m), q = split5(n); near(Math.hypot(p[0] - q[0], p[1] - q[1]), 1); assert.ok(m.every(Number.isInteger)); }
    const sums = new Set(T.corners.map((n) => n.reduce((a, b) => a + b))); assert.equal(sums.size, 4);
    assert.ok(T.corners.every((n) => { const p = split5(n); return Math.hypot(p[2], p[3]) < PHI + 1e-9; }));
  }
});

test("removing a junction never changes the resistance", () => {
  let wires = [[0, 1, 2], [1, 2, 1], [2, 3, 3], [3, 0, 1], [0, 4, 2], [1, 4, 1], [2, 4, 2], [3, 4, 1], [4, 5, 1], [1, 5, 3]]; const R = flow(wires, 0, 2).R;
  for (const k of [5, 4, 3, 1]) { wires = eliminate(wires, k); near(flow(wires, 0, 2).R, R, 1e-12); }
});

test("stripes and path knowledge share a fixed budget", () => {
  for (const g of [0, 0.3, 0.7, 1]) { const { V, D } = visibility(g); near(V * V + D * D, 1); }
  const at = { d: 0.42, k: 40, L: 1.4 }, values = (V) => Array.from({ length: 400 }, (_, i) => slitIntensity(i / 200 - 1, { ...at, V }));
  const swing = (v) => Math.max(...v) - Math.min(...v); assert.ok(swing(values(1)) > 5 * swing(values(0)));
});

test("a crowd needs 0.878 to agree, and spreading needs 3.3229 to make stripes", () => {
  near(syncThreshold(0.55), 0.878, 5e-4); near(TURING.threshold, 3.322876, 1e-6);
  const best = (rho) => Math.max(...Array.from({ length: 4000 }, (_, i) => growth((i + 1) / 500, rho)));
  assert.ok(best(TURING.threshold - 0.01) < 0); assert.ok(best(TURING.threshold + 0.01) > 0);
});

test("the cliff counts real rounding errors of this machine", () => {
  const close = cliffPatch(128, 0), far = cliffPatch(128, 14); assert.ok(close.bad > far.bad); assert.ok(close.bad > 10);
  assert.equal(close.wrong.reduce((a, b) => a + b, 0), close.bad);
});

test("the island shrinks and never loses the certified energy", () => {
  let last = Infinity; for (let K = 2; K <= 12; K++) { const [a, b, c, d] = islandWindow(K); assert.ok(a <= 1.392349 && b >= 1.392352, `lost at ${K}`); assert.ok((b - a) * (d - c) <= last + 1e-12); last = (b - a) * (d - c); }
  assert.ok(!survives(0.5, 0.6, 8));
});

test("colour is a closed circle", () => { assert.deepEqual(phaseRGB(0), phaseRGB(1)); assert.deepEqual(phaseRGB(-0.25), phaseRGB(0.75)); });
