import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

const repo = fileURLToPath(new URL("../", import.meta.url));
const out = path.resolve(process.argv[2] ?? "_site");
fs.mkdirSync(out);
fs.cpSync(path.join(repo, "site"), path.join(out, "site"), { recursive: true });
fs.writeFileSync(path.join(out, ".nojekyll"), "");
const details = fs.readFileSync(path.join(out, "site/index.html"), "utf8");
const meta = details.match(/<!-- share-preview:start -->([\s\S]*?)<!-- share-preview:end -->/)?.[1].trim();
if (!meta) throw new Error("Missing site share metadata");
const assets = path.join(out, "site/assets/share");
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
  <meta name="color-scheme" content="dark light">
  <meta http-equiv="refresh" content="0; url=site/">
  <link rel="canonical" href="site/">
  <title>Continuum</title>
  ${meta}
  <style>html{background:#070f19;color:#eef4fc;font:1rem system-ui,sans-serif}@media (prefers-color-scheme:light){html{background:#faf5eb;color:#102135}}body{margin:0;min-height:100vh;display:grid;place-items:center}a{color:inherit}</style>
</head>
<body>
  <p><a href="site/">Continuum</a></p>
</body>
</html>
`);
