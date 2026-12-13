import { engine, hex, hash, utf, equal, check } from "./core.mjs";
export async function test(wasm, expected) {
  let state;
  const pq = await engine(wasm, (b) => {
    for (let j = 0; j < b.length; j++) {
      state = (Math.imul(state, 1664525) + 1013904223) >>> 0;
      b[j] = state >>> 24;
    }
  });
  const lines = expected.trim().split(/\s+/);
  const timings = [];
  const m = utf("QS-AUTH-v2");
  for (let i = 0; i < 7; i++) {
    state = i + 1;
    const start = performance.now();
    const [p, s] = pq.keygen(i);
    const t = performance.now();
    const [c, k] = i < 3 ? [pq.sign(i, s, m)] : pq.enc(i, p);
    const u = performance.now();
    const d = i < 3 ? pq.verify(i, p, m, c) : pq.dec(i, s, c);
    timings.push(
      [t - start, u - t, performance.now() - u].map((x) => +x.toFixed(2)),
    );
    if (i >= 3) equal(k, d);
    for (const value of i < 3 ? [p, s, c] : [p, s, c, k, d]) {
      if (hex(await hash(value)) !== lines.shift())
        throw Error("KAT mismatch " + i);
    }
  }
  check(!lines.length);
  pq.destroy();
  return timings;
}
if (typeof process !== "undefined") {
  const { readFileSync: read } = await import("node:fs");
  console.log(
    JSON.stringify(
      await test(
        read(new URL("core.wasm", import.meta.url)),
        read(new URL("kat.txt", import.meta.url), "utf8"),
      ),
    ),
  );
}
