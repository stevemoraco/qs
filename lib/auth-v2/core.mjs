export const sizes = [
  [64, 128, 49856],
  [64, 128, 49856],
  [2592, 4896, 4627],
  [1357824, 14120, 208],
  [21520, 43088, 21696],
  [7237, 32, 14421],
  [1568, 3168, 1568],
];
export const utf = (s) => new TextEncoder().encode(s);
export const hex = (b) =>
  Array.from(b, (x) => x.toString(16).padStart(2, "0")).join("");
export const hash = async (b) =>
  new Uint8Array(await crypto.subtle.digest("SHA-512", b));
export function check(ok) {
  if (!ok) throw Error("Authentication failed");
}
export function exact(a, n) {
  check(a instanceof Uint8Array && a.length === n);
  return a;
}
export function equal(a, b) {
  exact(a, b.length);
  let d = 0;
  for (let i = 0; i < b.length; i++) d |= a[i] ^ b[i];
  check(d === 0);
}
export function join(...parts) {
  const n = parts.reduce((n, b) => n + b.length, 0);
  check(n <= 3200000);
  const out = new Uint8Array(n);
  let p = 0;
  for (const b of parts) {
    out.set(b, p);
    p += b.length;
  }
  return out;
}
export function split(data, lengths) {
  exact(
    data,
    lengths.reduce((a, b) => a + b, 0),
  );
  let p = 0;
  return lengths.map((n) => data.subarray(p, (p += n)));
}
export async function engine(wasm, fill = (b) => crypto.getRandomValues(b)) {
  const trap = () => {
    throw Error("WASM failure");
  };
  const digest = hex(
    new Uint8Array(await crypto.subtle.digest("SHA-256", wasm)),
  );
  check(
    digest ===
      "ae3404ea9652d59d5f7c20c148900983587383a4568abfb909766f747b6a375c",
  );
  const { instance } = await WebAssembly.instantiate(wasm, {
    wasi_snapshot_preview1: {
      fd_close: trap,
      fd_write: trap,
      fd_seek: trap,
      fd_fdstat_get: trap,
      proc_exit: trap,
    },
    qs: {
      random(p, n) {
        while (n > 0) {
          const k = Math.min(n, 65536);
          fill(mem.subarray(p, p + k));
          p += k;
          n -= k;
        }
      },
    },
  });
  const w = instance.exports,
    mem = new Uint8Array(w.memory.buffer);
  w._initialize();
  w.setup();
  function call(i, op, inputs, outputs) {
    const lengths = i === 7 ? [0, 0, 64] : sizes[i];
    const lens = [...lengths, 32, inputs[4]?.length ?? 0];
    check(lens[4] <= 3200000);
    const view = (k) => mem.subarray(w.area(k), w.area(k) + lens[k]);
    try {
      for (const [k, b] of Object.entries(inputs))
        view(+k).set(exact(b, lens[k]));
      check(w.run(i, op, lens[4]) === 0);
      return outputs.map((k) => view(k).slice());
    } finally {
      for (let k = 0; k < 5; k++) view(k).fill(0);
    }
  }
  return {
    keygen: (i) => call(i, 0, {}, [0, 1]),
    sign: (i, sk, m) => call(i, 1, { 1: sk, 4: m }, [2])[0],
    verify: (i, pk, m, s) => call(i, 2, { 0: pk, 2: s, 4: m }, []),
    enc: (i, pk) => call(i, 1, { 0: pk }, [2, 3]),
    dec: (i, sk, c) => call(i, 2, { 1: sk, 2: c }, [3])[0],
    shake: (m) => call(7, 0, { 4: m }, [2])[0],
    destroy: () => mem.fill(0),
  };
}
