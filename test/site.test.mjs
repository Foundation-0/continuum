// Checks for the static site: the page loads its own engine and nothing
// else, links and imports resolve, every section has a field picture and
// a margin form, the fonts are licensed, and the atlas agrees with itself
// between the HTML links and the instrument data.
import { test } from "node:test";
import assert from "node:assert/strict";
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
const repo = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const read = (rel) => fs.readFileSync(path.join(repo, rel), "utf8");
const html = read("site/index.html");

function resolves(fromFile, ref) {
  const clean = ref.split("#")[0].split("?")[0];
  if (!clean) return true;
  const target = path.resolve(path.dirname(fromFile), clean);
  if (!target.startsWith(repo)) return false;
  if (fs.existsSync(target) && fs.statSync(target).isFile()) return true;
  return fs.existsSync(target) && fs.statSync(target).isDirectory() && fs.existsSync(path.join(target, "index.html"));
}
const isExternal = (r) => /^(?:[a-z][a-z0-9+.-]*:|\/\/|#)/i.test(r);

test("the page has a title, one main landmark and its own engine", () => {
  assert.match(html, /<title>[^<]+<\/title>/);
  assert.equal([...html.matchAll(/<main id="main">/g)].length, 1);
  for (const need of ["assets/continuum.css", "assets/continuum.js"]) {
    assert.ok(html.includes(need), `index.html does not load ${need}`);
  }
  for (const gone of ["site.css", "loom.js", "theme.js", "condense", "reading-weave"]) {
    assert.ok(!html.includes(gone), `index.html still references ${gone}`);
  }
});

test("every relative href, src, import and fetch resolves", () => {
  const files = ["site/index.html", "site/assets/continuum.js", "site/assets/continuum-math.js", "site/assets/engine.js", "site/assets/field.js", "site/assets/continuum.css"];
  const bad = [];
  for (const rel of files) {
    const abs = path.join(repo, rel);
    const text = fs.readFileSync(abs, "utf8");
    const refs = [
      ...[...text.matchAll(/\b(?:href|src)\s*=\s*"([^"]*)"/g)].map((m) => m[1]).filter((r) => r && !isExternal(r)),
      ...[...text.matchAll(/\bfrom\s+"(\.{1,2}\/[^"]+)"/g)].map((m) => m[1]),
      ...[...text.matchAll(/url\((fonts\/[^)]+)\)/g)].map((m) => m[1]),
    ];
    for (const ref of refs) if (!resolves(abs, ref)) bad.push(`${rel}: ${ref}`);
  }
  assert.deepEqual(bad, []);
});

test("every in-page anchor lands on a section that exists", () => {
  const ids = new Set([...html.matchAll(/\bid="([^"]+)"/g)].map((m) => m[1]));
  for (const m of html.matchAll(/href="#([^"]+)"/g)) assert.ok(ids.has(m[1]), `#${m[1]} has no target`);
});

test("every section has a field picture, a margin form and a rail stop, in order", async () => {
  const ids = [...html.matchAll(/<section id="([^"]+)" data-plate="[^"]+">/g)].map((m) => m[1]);
  assert.equal(ids.length, 7);
  const { FORMS } = await import("../site/assets/continuum-math.js");
  for (const id of ids) assert.ok(id in FORMS, `no margin form for ${id}`);
  const js = read("site/assets/continuum.js");
  const phaseIds = [...js.matchAll(/\{ id: "([^"]+)", name: "/g)].map((m) => m[1]);
  assert.deepEqual(phaseIds, ids, "PHASES must follow the sections in order");
  const rail = [...html.matchAll(/<li><a href="#([^"]+)"><b>/g)].map((m) => m[1]);
  assert.deepEqual(rail, ids, "the rail lists the sections in order");
});

test("the field shader has one picture per section", () => {
  const glsl = read("site/assets/field.js");
  const branches = [...glsl.matchAll(/if \(k == (\d)\) return/g)].map((m) => Number(m[1]));
  assert.deepEqual(branches, [0, 1, 2, 3, 4, 5], "phases 0..5 branch, 6 is the fall-through");
});

test("every vendored font ships with its licence", () => {
  const fonts = fs.readdirSync(path.join(repo, "site/assets/fonts"));
  assert.ok(fonts.length > 0);
  for (const f of fonts) {
    const fam = f.startsWith("source-serif-4") ? "source-serif-4" : f.startsWith("jetbrains-mono") ? "jetbrains-mono" : null;
    assert.ok(fam, `unexpected font ${f}`);
    assert.match(read(`licenses/OFL-1.1-${fam}.txt`), /SIL Open Font License, Version 1\.1/);
  }
});

test("the atlas HTML links and the instrument data agree", () => {
  const js = read("site/assets/continuum.js");
  const rows = [...js.matchAll(/\{\s*name: "([^"]+)", file: "([^"]+)", bytes: (\d+), audit: "([^"]+)", family: "([^"]+)", href: "([^"]+)"/g)];
  assert.equal(rows.length, 7, "expected seven instruments");
  for (const [, , file, bytes, audit, , href] of rows) {
    assert.ok(Number(bytes) > 0, `${file} needs a byte size`);
    assert.ok(html.includes(`href="${href}"`), `index.html does not link ${file}`);
    assert.ok(html.includes(`>${file}</a>`), `index.html does not name ${file}`);
    assert.ok(html.includes(audit), `index.html does not carry ${audit}`);
  }
});
