import { Worker } from "node:worker_threads";
import { readFileSync } from "node:fs";
import { check } from "../../../../lib/auth-v2/core.mjs";
import { loadService, custodyKey } from "../../../../lib/auth-v2/custody.mjs";
import { authV2 } from "./auth-v2.mjs";

export function pool(workerData, size = 2) {
  const workers = new Set(),
    queue = [];
  function drain() {
    for (const slot of workers) {
      if (!queue.length) break;
      if (slot.job) continue;
      slot.job = queue.shift();
      slot.worker.ref();
      slot.worker.postMessage(slot.job.args);
    }
  }
  function replace(delay) {
    setTimeout(() => spawn(Math.min(delay * 2, 10000)), delay).unref();
  }
  function spawn(delay = 100) {
    if (workers.size >= size) return;
    let worker;
    try {
      worker = new Worker(new URL("./server-worker.mjs", import.meta.url), {
        workerData,
        env: {},
      });
    } catch {
      replace(delay);
      return;
    }
    const slot = { worker };
    workers.add(slot);
    worker.on("message", ({ value, failed }) => {
      delay = 100;
      if (failed) slot.job.reject(Error());
      else slot.job.resolve(value);
      slot.job = null;
      worker.unref();
      drain();
    });
    worker.on("error", () => {});
    worker.on("exit", () => {
      workers.delete(slot);
      replace(delay);
      slot.job?.reject(Error());
      if (!workers.size) for (const job of queue.splice(0)) job.reject(Error());
    });
    worker.unref();
    drain();
  }
  for (let i = 0; i < size; i++) spawn();
  return (...args) =>
    new Promise((resolve, reject) => {
      check(queue.length < 32 && workers.size);
      queue.push({ args, resolve, reject });
      drain();
    });
}

export function productionV2(db, requireAuth) {
  let ready;
  async function setup() {
    const service = await loadService();
    const wasm = readFileSync(
      new URL(
        import.meta.url.endsWith("/index.mjs")
          ? "./core.wasm"
          : "../../../../lib/auth-v2/core.wasm",
        import.meta.url,
      ),
    );
    const pin = Buffer.from(process.env.QS_V2_ROOT_SHA512, "hex");
    const stateKey = custodyKey("QS_V2_STATE_KEY");
    const run = pool({ wasm, service, pin });
    return authV2({ db, requireAuth, service, wasm, stateKey, run });
  }
  return async (req, res, next) => {
    if (!process.env.QS_V2_SERVICE_FILE && !process.env.QS_V2_SERVICE_B64)
      return res.status(404).end();
    try {
      ready ??= setup();
      (await ready)(req, res, next);
    } catch {
      ready = undefined;
      res.status(503).end();
    }
  };
}
