// Assemble the published site in a new folder: node scripts/build-pages.mjs [folder]
//
// The site describes work from open pull requests. Each such work names its
// folder, and this script looks for that folder: once a request is merged, the
// next build links to the files on main instead of the request. No page needs
// editing. SITE_URL is the public address, which the Pages workflow passes in.
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { articleHTML, listHTML } from "../site/assets/work-html.js";

const repo = fileURLToPath(new URL("../", import.meta.url));
const out = path.resolve(process.argv[2] ?? "_site"), site = path.join(out, "site");
const HOME = "https://foundation-0.github.io/continuum/", home = (process.env.SITE_URL || HOME).replace(/\/*$/, "/");
fs.mkdirSync(out);
fs.cpSync(path.join(repo, "site"), site, { recursive: true });
fs.writeFileSync(path.join(out, ".nojekyll"), "");

const read = (name) => fs.readFileSync(path.join(site, name), "utf8"), write = (name, text) => fs.writeFileSync(path.join(site, name), text);
const between = (html, mark, text) => {
  const [a, b] = [`<!-- ${mark}:start -->`, `<!-- ${mark}:end -->`], i = html.indexOf(a), j = html.indexOf(b);
  if (i < 0 || j < i) throw new Error(`Missing ${mark} markers`);
  return text === undefined ? html.slice(i + a.length, j).trim() : html.slice(0, i + a.length) + "\n" + text + "\n" + html.slice(j);
};

// Which works have reached main?
const { works, themes } = JSON.parse(read("data/works.json"));
for (const w of works) if (w.pr && fs.existsSync(path.join(repo, w.path))) w.landed = true;
write("data/works.json", JSON.stringify({ themes, works }));

const meta = between(read("index.html"), "share-preview").replaceAll(HOME, home);
if (!meta) throw new Error("Missing site share metadata");
write("index.html", between(read("index.html"), "share-preview", meta));
const plain = (w) => `everything.html#${w.id}`; // links that work before, or without, JavaScript
write("atlas.html", between(between(read("atlas.html"), "share-preview", meta), "works", listHTML(works, themes, plain)));
write("everything.html", `<!doctype html>
<html lang="en">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <title>Every work · Continuum</title>
  <meta name="description" content="All ${works.length} pieces of research in Continuum on one plain page.">
  <meta name="theme-color" content="#0a0911">
  <link rel="stylesheet" href="assets/base.css">
  <link rel="stylesheet" href="assets/journey.css">
  <link rel="stylesheet" href="assets/atlas.css">
</head>
<body class="atlas reading">
  <header class="bar"><a class="home" href="index.html">Continuum</a><a href="atlas.html">The map</a></header>
  <main id="main"><div id="reader">
    <h1>Every work</h1>
    ${works.map((w) => articleHTML(w, { works, themes, level: 2 })).join("\n")}
  </div></main>
</body>
</html>
`);

const assets = path.join(site, "assets/share");
fs.mkdirSync(assets, { recursive: true });
for (const name of ["continuum-card.jpg", "continuum-icon.png"]) {
  // Keep source assets textual for the repository-wide audit; publish regular images.
  const source = fs.readFileSync(path.join(repo, "share", name + ".b64"), "ascii");
  fs.writeFileSync(path.join(assets, name), Buffer.from(source, "base64"));
}
fs.writeFileSync(path.join(out, "index.html"), `<!doctype html>
<html lang="en">
<head>
  <meta charset="utf-8">
  <meta name="color-scheme" content="dark">
  <meta http-equiv="refresh" content="0; url=site/">
  <link rel="canonical" href="site/">
  <title>Continuum</title>
  ${meta}
  <style>html{background:#0a0911;color:#f3ecdf;font:1rem system-ui,sans-serif}body{margin:0;min-height:100vh;display:grid;place-items:center}a{color:inherit}</style>
</head>
<body>
  <p><a href="site/">Continuum</a></p>
</body>
</html>
`);
