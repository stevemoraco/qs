import { readFile } from "node:fs/promises";
import assert from "node:assert/strict";
import test from "node:test";
import { SEO_PAGES, pageUrl, ogImageUrl } from "../artifacts/web/seo/pages.mjs";
import { encryptMessage } from "../artifacts/web/src/lib/crypto.ts";

const load = file => readFile(new URL("../" + file, import.meta.url), "utf8");
const dist = "artifacts/web/dist/public/";
for (const page of SEO_PAGES) {
  test("built metadata for " + page.path, async () => {
    const html = await load(dist + (page.path === "/" ? "index" : page.slug) + ".html");
    assert.ok(html.includes('<link rel="canonical" href="' + pageUrl(page) + '"'));
    assert.ok(html.includes('property="og:image" content="' + ogImageUrl(page) + '"'));
    assert.doesNotMatch(html, /passkey|webAuthn|\bzdr\b|phala|p-256/i);
    if (page.path === "/app") assert.match(html, /noindex, nofollow/);
    if (page.path !== "/") {
      const conf = await load("artifacts/web/.replit-artifact/artifact.toml");
      const rule = conf.indexOf('from = "' + page.path + '"\nto = "/' + page.slug + '.html"');
      assert.ok(rule >= 0 && rule < conf.indexOf('from = "/*"'));
    }
  });
}

test("large encrypted payloads round trip without spreading the whole buffer", async () => {
  globalThis.window = { crypto: globalThis.crypto };
  try {
    const text = "☀".repeat(50000);
    const { rawKey, nonce, ciphertext } = await encryptMessage(text);
    try {
      const key = await crypto.subtle.importKey("raw", rawKey, "AES-GCM", false, ["decrypt"]);
      const clear = await crypto.subtle.decrypt({name: "AES-GCM", iv: Buffer.from(nonce,"base64")}, key, Buffer.from(ciphertext,"base64"));
      assert.equal(new TextDecoder().decode(clear), text);
    } finally { rawKey.fill(0); }
  } finally { delete globalThis.window; }
});
