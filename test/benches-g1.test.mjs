// Independent facts for the first group of benches: numbers from the studies, not re-derivations.
import test from "node:test";
import assert from "node:assert/strict";
const load = (id) => import(`../site/assets/benches/${id}.js`);
const near = (a, b, e = 1e-9, m = "") => assert.ok(Math.abs(a - b) <= e, `${m} ${a} is not ${b}`);
const IDS = ["continuum-silisphere-v1", "caelis-v1", "caelis-continuum-inversion-v1", "caelis-sleep-resolvent", "causal-currents-continuum", "causal-endocrine-gating", "platonic-whitening-caelis", "latent-codec-duality", "cross-arch-gauge-intertwiner", "nimbus-sheaf-lean", "sm86-workqueue-verifier"];

test("every bench has a drawing, a sentence and controls", async () => {
  for (const id of IDS) { const { default: d } = await load(id); assert.equal(typeof d.draw, "function", id); assert.equal(typeof d.say, "function", id); assert.ok(d.controls.length >= 2, id); }
});

test("notation: ten in base 7 has the marks of thirteen in base 10", async () => {
  const { marks, sameMarks } = await load("continuum-silisphere-v1");
  assert.deepEqual(marks(10, 7), [1, 3]); assert.deepEqual(marks(13, 10), [1, 3]);
  for (const [n, b] of [[5, 3], [12, 10], [15, 13]]) assert.deepEqual(marks(n, b), [1, 2]);
  const same = sameMarks(1, 3).map(String); assert.ok(same.includes("10,7") && same.includes("13,10")); assert.equal(same.length, 10);
});

test("tables: 64 of 64 triples associate for A and 32 for B, while the pairwise tallies agree", async () => {
  const { A, B, both, agreeing, tableStats } = await load("caelis-v1");
  assert.equal(agreeing(A), 64); assert.equal(agreeing(B), 32); assert.deepEqual(both(B, 0, 2, 3), [0, 1]);
  A.forEach((r, a) => r.forEach((v, b) => assert.equal(v, (a + b) % 4)));
  assert.deepEqual(tableStats(A), tableStats(B)); assert.ok(tableStats(B).symmetric && tableStats(B).latin);
});

test("triangles: the small table gives the total over every triple", async () => {
  const { table, total, gram3, share, triangles, nth } = await load("caelis-continuum-inversion-v1");
  assert.equal(triangles(2048), 1429559296);
  assert.equal(gram3([1, 0, 0], [0, 2, 0], [0, 0, 3]), 36); assert.equal(gram3([1, 0, 0], [0, 2, 0], [0, 0, -3]), 36); assert.equal(gram3([1, 2, 3], [4, 5, 6], [5, 7, 9]), 0);
  const U = Array.from({ length: 13 }, (_, i) => [Math.sin(i * 1.7), Math.cos(i * 2.3), Math.sin(i * 0.9 + 1)]), w = 1 / 13, S = table(U); let all = 0; const own = U.map(() => 0);
  U.forEach((u, i) => U.forEach((v) => U.forEach((x) => { const q = gram3(u, v, x); all += w ** 3 * q; own[i] += w * w * q; })));
  near(total(S), all, 1e-12); U.forEach((u, i) => near(share(S, u), own[i], 1e-12));
  const D = S[0][0] * (S[1][1] * S[2][2] - S[1][2] ** 2) - S[0][1] * (S[0][1] * S[2][2] - S[1][2] * S[0][2]) + S[0][2] * (S[0][1] * S[1][2] - S[1][1] * S[0][2]); near(total(S), 6 * D, 1e-12);
  const seen = new Set(); for (let r = 0; r < triangles(13); r++) { const [i, j, k] = nth(r); assert.ok(0 <= i && i < j && j < k && k < 13); seen.add(`${i},${j},${k}`); } assert.equal(seen.size, 286);
  assert.deepEqual(nth(triangles(2048) - 1), [2045, 2046, 2047]);
});

test("importance: six scores add up to 27891/7538 and never reach 4", async () => {
  const { START, scores } = await load("caelis-sleep-resolvent"), L = scores(START, 1);
  [0.5636, 0.7718, 0.5791, 0.6921, 0.407, 0.6865].forEach((v, i) => near(L[i], v, 6e-5)); near(L.reduce((a, b) => a + b), 27891 / 7538, 1e-12);
  for (const lam of [0.001, 10, 1000]) { const l = scores(START, lam); assert.ok(l.every((v) => v >= 0 && v < 1)); assert.ok(l.reduce((a, b) => a + b) < 4); }
});

test("three rooms: the current is 11/26 for one set of rates and 0 for the other", async () => {
  const { stationary } = await load("causal-currents-continuum"), rates = (a, b, c, d, e, f) => ({ a, b, c, d, e, f });
  const q = stationary(rates(3, 2, 2, 1, 1, 1)); [7, 10, 9].forEach((v, i) => near(q.pi[i], v / 26)); near(q.J, 11 / 26); assert.equal(q.Z, 26);
  near(3 * q.pi[0] - q.pi[1], 11 / 26); near(2 * q.pi[1] - q.pi[2], 11 / 26); near(2 * q.pi[2] - q.pi[0], 11 / 26); // the same current crosses every doorway
  const r = stationary(rates(2, 3, 1, 3, 1, 2)); [3, 2, 6].forEach((v, i) => near(r.pi[i], v / 11)); assert.equal(r.J, 0);
});

test("lamps: 59 flips against none, spikes at 38 and 50, and an average that escapes", async () => {
  const { lamps, SIGNALS } = await load("causal-endocrine-gating"), a = lamps(SIGNALS.flicker(), 1 / 8);
  assert.equal(a.fastFlips.length, 59); assert.equal(a.slowFlips.length, 0); assert.ok(Math.min(...a.avg) > 0.495 && Math.max(...a.avg) <= 0.5625);
  const b = lamps(SIGNALS.spikes(), 1 / 8); assert.equal(b.fastFlips.length, 10); assert.deepEqual(b.slowFlips, [38, 50]);
  const c = lamps(SIGNALS.step(), 1 / 8); assert.deepEqual(c.fastFlips, [30]); assert.ok(c.slowFlips[0] > 30);
  assert.ok(Math.max(...lamps(SIGNALS.step(), 5 / 4).avg) > 7 / 8);
});

test("whitening: blind to every reversible stretch, while raw lengths see all but turns and flips", async () => {
  const { X, move, det, whiteGap, rawGap, whiten } = await load("platonic-whitening-caelis"); assert.equal(X.length, 40);
  for (const A of [[[1, -1.5], [0, 1]], [[2, 0], [0, 2 / 3]], [[1, 0], [0, -1]], [[0.6, 0.8], [-0.8, 0.6]]]) near(whiteGap(X, move(X, A)), 0, 1e-9);
  assert.ok(rawGap(X, move(X, [[1, -1.5], [0, 1]])) > 1); assert.ok(rawGap(X, move(X, [[2, 0], [0, 2 / 3]])) > 1);
  near(rawGap(X, move(X, [[0.6, 0.8], [-0.8, 0.6]])), 0, 1e-9); near(rawGap(X, move(X, [[1, 0], [0, -1]])), 0, 1e-9); assert.equal(det([[1, 0], [0, -1]]), -1);
  assert.equal(whiten(move(X, [[1, 2], [2, 4]])), null);
});

test("turning keeps the energy, halving leaves (9/25)^t, and one start vanishes at once", async () => {
  const { run, energy, rewind } = await load("latent-codec-duality"), a = run([1, 0], 12, false), b = run([1, 0], 12, true);
  near(energy(a[12]), 1, 1e-12); [0.36, 0.1296, 0.046656].forEach((v, t) => near(energy(b[t + 1]), v, 1e-12)); near(2 * energy(b[12]), 0.0000095, 5e-8); assert.ok(1 / energy(b[12]) > 200000);
  const home = rewind(a[12], 12); near(home[0], 1, 1e-12); near(home[1], 0, 1e-12); assert.ok(energy(rewind(b[12], 12)) < 1e-5); near(energy(run([0.8, 0.6], 1, true)[1]), 0, 1e-30);
});

test("network: positive balanced dials change nothing, a negative or unbalanced one does", async () => {
  const { net, drift, ONE } = await load("cross-arch-gauge-intertwiner");
  assert.ok(drift([3, 0.2, 1.4, 0.8, 2.9, 0.4]) < 1e-12); assert.ok(drift([1, 1, -1, 1, 1, 1]) > 0.5); assert.ok(drift([2, 1, 1, 1, 1, 1], false) > 0.5); assert.deepEqual(net(0.3, -0.2, ONE), net(0.3, -0.2, ONE, false));
});

test("loops: three 3-4-5 turns leave 968/125, four quarter turns leave nothing", async () => {
  const { loop, edgeTurn } = await load("nimbus-sheaf-lean"), h = loop([0.5, 0.5, 0.5]); near(h.cos, -117 / 125, 1e-12); near(h.sin, 44 / 125, 1e-12); near(h.gap, 968 / 125, 1e-12);
  near((edgeTurn(0.5) * 180) / Math.PI, 53.13, 0.005); near(loop([1, 1, 1, 1]).gap, 0, 1e-12); near(loop([1, 1, 0, 0]).gap, 8, 1e-12);
});

test("work queue: every reachable position is safe, and the state counts match the source", async () => {
  const { begin, move, advance, canAdvance, holding, movesLeft } = await load("sm86-workqueue-verifier"), key = (q) => JSON.stringify([q.next, q.done, q.round, q.ws]), copy = (q) => structuredClone(q);
  const explore = (T, W, rounds) => { const first = begin(T, W), seen = new Map([[key(first), first]]), todo = [first];
    while (todo.length) { const q = todo.pop(); if (q.round >= rounds) continue; const nexts = [];
      for (let i = 0; i < W; i++) { const n = copy(q); if (move(n, i)) { assert.equal(movesLeft(n), movesLeft(q) - 1); nexts.push(n); } } if (canAdvance(q)) { const n = copy(q); advance(n); nexts.push(n); }
      assert.ok(nexts.length, "never stuck"); for (const n of nexts) { const held = n.ws.filter((w) => w[0] === "claimed").map((w) => w[1]); assert.equal(new Set(held).size, held.length); assert.equal(n.done + holding(n), n.next); if (!seen.has(key(n))) { seen.set(key(n), n); todo.push(n); } } }
    return seen.size; };
  for (const [T, W, e, n] of [[1, 2, 2, 13], [2, 1, 2, 15], [2, 2, 1, 24], [3, 1, 1, 11], [2, 3, 1, 46], [3, 2, 1, 53]]) assert.equal(explore(T, W, e), n, `T=${T} W=${W}`);
  const bad = begin(2, 2); [0, 1, 0, 1].forEach((i) => move(bad, i, true)); assert.deepEqual(bad.ws, [["claimed", 0], ["claimed", 0]]);
});
