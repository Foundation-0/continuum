// The site holds together: links and imports resolve, every work has a bench
// and an honest label, fonts are licensed, and a merged pull request needs no edit.
import { test } from "node:test";
import assert from "node:assert/strict";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { execFileSync } from "node:child_process";
import { fileURLToPath } from "node:url";
import { GRADES, articleHTML, sourceOf } from "../site/assets/work-html.js";

const repo = path.resolve(path.dirname(fileURLToPath(import.meta.url)), ".."), read = (rel) => fs.readFileSync(path.join(repo, rel), "utf8");
const pages = ["site/index.html", "site/atlas.html"], { works, themes } = JSON.parse(read("site/data/works.json")), byId = new Map(works.map((w) => [w.id, w]));
const code = fs.readdirSync(path.join(repo, "site/assets"), { recursive: true }).map(String).filter((f) => /\.(js|css)$/.test(f)).map((f) => path.join("site/assets", f));
const built = "everything.html"; // written by the build
const ids = (html) => new Set([...html.matchAll(/\bid="([^"]+)"/g)].map((m) => m[1]));

test("every local link, script, import and font resolves", () => {
  const bad = [];
  for (const rel of [...pages, ...code]) {
    const text = read(rel), dir = path.dirname(path.join(repo, rel));
    const refs = [...(rel.endsWith(".html") ? [...text.matchAll(/\b(?:href|src)="([^"]*)"/g)] : []), ...text.matchAll(/\bfrom\s+"(\.{1,2}\/[^"]+)"/g), ...text.matchAll(/url\((fonts\/[^)]+)\)/g)].map((m) => m[1]);
    for (const r of refs) if (!/^([a-z]+:|#|$)/i.test(r) && r !== built && !fs.existsSync(path.join(dir, r.split("#")[0]))) bad.push(`${rel}: ${r}`);
  }
  assert.deepEqual(bad, []);
});

test("no page or script loads anything from another site", () => {
  for (const rel of [...pages, ...code]) for (const m of read(rel).matchAll(/(?:src="|<link rel="(?:stylesheet|preload)"[^>]*href="|import\(?\s*["'`]|fetch\(["'`]|url\()(https?:\/\/[^"')]+)/g)) assert.fail(`${rel} loads ${m[1]}`);
});

test("each page has one title, one main and one first heading", () => {
  for (const rel of pages) { const html = read(rel); for (const tag of [/<title>[^<]+<\/title>/g, /<main id="main">/g, /<h1/g]) assert.equal([...html.matchAll(tag)].length, 1, `${rel} ${tag}`); }
});

test("the journey's links reach a chapter or a work, with the grade that work has", () => {
  const html = read("site/index.html"), here = ids(html);
  for (const m of html.matchAll(/href="#([^"]+)"/g)) assert.ok(here.has(m[1]), m[1]);
  for (const m of html.matchAll(/atlas\.html#([\w-]+)/g)) assert.ok(byId.has(m[1]), m[1]);
  const finds = [...html.matchAll(/<li><a href="atlas\.html#([\w-]+)">.*?data-g="(\w+)">([^<]+)</g)]; assert.ok(finds.length > 30);
  for (const [, id, g, name] of finds) { assert.equal(g, byId.get(id).grade, id); assert.equal(name, GRADES[g][0], id); }
  assert.ok(html.includes(`all ${works.length} works`), "the count of works on the page is out of date");
});

test("each chapter has a world, and each theme a chapter", async () => {
  const { WORLDS } = await import("../site/assets/worlds.js"), html = read("site/index.html");
  const order = [...html.matchAll(/data-world="([^"]+)"/g)].map((m) => m[1]); assert.deepEqual(order, WORLDS.map((w) => w.id));
  for (const t of Object.values(themes)) assert.ok(order.includes(t.world), t.name);
});

test("every work is complete, and says what it does not show", () => {
  assert.equal(byId.size, works.length);
  for (const w of works) {
    for (const k of ["title", "formal", "hook", "first", "result", "path"]) assert.ok(w[k]?.trim(), `${w.id} has no ${k}`);
    assert.ok(w.grade in GRADES, w.id); assert.ok(w.theme in themes, w.id); assert.ok(w.theorems.length, w.id); assert.ok(w.limits.length, w.id);
    if (w.grade === "proved") assert.ok(w.lean > 0, `${w.id} is graded proved without Lean`);
    for (const id of w.related) assert.ok(byId.has(id) && id !== w.id, `${w.id} -> ${id}`);
    if (!w.pr) assert.ok(fs.existsSync(path.join(repo, w.path)), `${w.id}: ${w.path} is not here`);
    assert.ok(!("notes" in w) && !("visual" in w), `${w.id} carries an author's note`);
  }
});

test("every work has a bench, and every bench a work", async () => {
  const dir = path.join(repo, "site/assets/benches"), have = fs.readdirSync(dir).filter((f) => !f.startsWith("_")).map((f) => f.replace(/\.js$/, ""));
  assert.deepEqual(have.sort(), works.map((w) => w.id).sort());
  for (const id of have) { const { default: b } = await import(path.join(dir, `${id}.js`)); assert.equal(typeof b.draw, "function", id); assert.equal(typeof b.say, "function", id); }
});

test("text from the catalogue cannot become markup", () => {
  const w = { ...works[0], title: '<img src=x onerror="1">', hook: "a<b & c", related: [] }, html = articleHTML(w, { works, themes });
  assert.ok(!html.includes("<img")); assert.ok(html.includes("a&lt;b &amp; c"));
});

test("every font ships with its licence", () => {
  for (const f of fs.readdirSync(path.join(repo, "site/assets/fonts"))) { const family = ["source-serif-4", "jetbrains-mono", "anybody"].find((n) => f.startsWith(n)); assert.ok(family, f); assert.match(read(`licenses/OFL-1.1-${family}.txt`), /SIL Open Font License, Version 1\.1/i); }
});

test("the build follows merges and the public address by itself", () => {
  const tmp = fs.mkdtempSync(path.join(os.tmpdir(), "continuum-site-")), out = path.join(tmp, "public");
  try {
    execFileSync(process.execPath, [path.join(repo, "scripts/build-pages.mjs"), out], { env: { ...process.env, SITE_URL: "https://example.org/x" } });
    const page = (f) => fs.readFileSync(path.join(out, f), "utf8"), all = page("site/everything.html"), atlas = page("site/atlas.html"), have = ids(all);
    for (const w of works) {
      assert.ok(have.has(w.id), w.id); assert.ok(atlas.includes(`everything.html#${w.id}"`), w.id);
      const landed = !w.pr || fs.existsSync(path.join(repo, w.path)), { href } = sourceOf({ ...w, landed });
      assert.equal(href.includes("/pull/"), !landed, w.id); assert.ok(all.includes(`href="${href}"`), href);
    }
    for (const f of ["index.html", "site/index.html", "site/atlas.html"]) { assert.ok(page(f).includes('og:image" content="https://example.org/x/site/assets/share/continuum-card.jpg"'), f); assert.ok(!page(f).includes("foundation-0.github.io"), f); }
  } finally { fs.rmSync(tmp, { recursive: true, force: true }); }
  const w = { pr: 7, path: "studies/a/README.md" };
  assert.match(sourceOf(w).href, /\/pull\/7$/); assert.match(sourceOf({ ...w, landed: true }).href, /\/blob\/main\/studies\/a\/README\.md$/);
});
