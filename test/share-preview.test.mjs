import {test} from "node:test";
import assert from "node:assert/strict";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import {execFileSync} from "node:child_process";
import {fileURLToPath} from "node:url";

test("both public entry URLs offer the same share preview without JavaScript", () => {
  const tmp = fs.mkdtempSync(path.join(os.tmpdir(), "continuum-share-"));
  const out = path.join(tmp, "public");
  try {
    execFileSync(process.execPath, [fileURLToPath(new URL("../scripts/build-pages.mjs", import.meta.url)), out]);
    for (const page of ["index.html", "site/index.html"]) {
      const html = fs.readFileSync(path.join(out, page), "utf8");
      assert.match(html, /name="twitter:card" content="summary_large_image"/);
      assert.match(html, /property="og:title" content="Continuum"/);
      const image = html.match(/property="og:image" content="([^"]+)"/)?.[1];
      assert.equal(image, html.match(/name="twitter:image" content="([^"]+)"/)?.[1]);
      const url = new URL(image);
      assert.equal(url.protocol, "https:");
      assert.equal(url.origin, "https://foundation-0.github.io");
      const jpg = fs.readFileSync(path.join(out, url.pathname.replace(/^\/continuum\//, "")));
      assert.equal(jpg.readUInt16BE(0), 0xffd8);
      assert.ok(jpg.length < 1_048_576);
      const icon = fs.readFileSync(path.join(out, "site/assets/share/continuum-icon.png"));
      assert.equal(icon.readUInt32BE(16), 180);
      assert.equal(icon.readUInt32BE(20), 180);
    }
  } finally {
    fs.rmSync(tmp, {recursive: true, force: true});
  }
});
