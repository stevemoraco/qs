import { Worker } from "node:worker_threads";
import { readFileSync } from "node:fs";
import { check, engine } from "../../../../lib/auth-v2/core.mjs";
import {
  configuredCustody,
  bootstrapCustody,
  custodyKey,
} from "../../../../lib/auth-v2/custody.mjs";
import { authV2, transaction } from "./auth-v2.mjs";

export function pool(workerData, size = 2) {
  let closed = false;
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
    if (closed || workers.size >= size) return;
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
      if (closed) void worker.terminate();
      worker.unref();
      drain();
    });
    worker.on("error", () => {});
    worker.on("exit", () => {
      workers.delete(slot);
      if (!closed) replace(delay);
      slot.job?.reject(Error());
      if (!workers.size) for (const job of queue.splice(0)) job.reject(Error());
    });
    worker.unref();
    drain();
  }
  for (let i = 0; i < size; i++) spawn();
  const run = (...args) =>
    new Promise((resolve, reject) => {
      check(!closed && queue.length < 32 && workers.size);
      queue.push({ args, resolve, reject });
      drain();
    });
  run.close = () => {
    closed = true;
    for (const job of queue.splice(0)) job.reject(Error());
    for (const slot of workers) if (!slot.job) void slot.worker.terminate();
  };
  return run;
}

export function productionV2(db, requireAuth) {
  let ready, active;
  let retryAt = 0;
  async function setup() {
    const wasm = readFileSync(
      new URL(
        import.meta.url.endsWith("/index.mjs")
          ? "./core.wasm"
          : "../../../../lib/auth-v2/core.wasm",
        import.meta.url,
      ),
    );
    const pq = await engine(wasm);
    try {
      const explicit = [
        "QS_V2_SERVICE_FILE",
        "QS_V2_SERVICE_B64",
        "QS_V2_SERVICE_KEY",
      ].some((k) => process.env[k] !== undefined);
      const { service, pin, stateKey, refreshAt } = explicit
        ? await configuredCustody(pq)
        : await transaction(db, (tx) => bootstrapCustody(tx, pq));
      const state =
        process.env.QS_V2_STATE_KEY !== undefined
          ? custodyKey("QS_V2_STATE_KEY")
          : stateKey;
      const run = pool({ wasm, service, pin });
      const router = authV2({
        db,
        requireAuth,
        service,
        wasm,
        stateKey: state,
        run,
      });
      return { router, refreshAt, run };
    } finally {
      pq.destroy();
    }
  }
  return async (req, res, next) => {
    try {
      if (!active || Date.now() >= active.refreshAt) {
        // Bound repeated expensive failures before the router rate limiter exists.
        check(Date.now() >= retryAt);
        ready ??= setup()
          .then((nextService) => {
            active?.run.close();
            active = nextService;
          })
          .catch(() => {
            retryAt = Date.now() + 30000;
            throw Error("Authentication failed");
          })
          .finally(() => {
            ready = undefined;
          });
        await ready;
      }
      active.router(req, res, next);
    } catch {
      res.set("Cache-Control", "no-store").status(503).end();
    }
  };
}
