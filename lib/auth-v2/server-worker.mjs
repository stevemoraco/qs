import { parentPort, workerData } from "node:worker_threads";
import { engine, equal } from "./core.mjs";
import { certifiedService } from "./protocol.mjs";
import { operations } from "./operations.mjs";
const { wasm, service, pin } = workerData;
const pq = await engine(wasm);
equal(await certifiedService(pq, service.certificate, pin), service.pub);
const run = operations(pq, service);
parentPort.on("message", async (args) => {
  try {
    const value = await run(...args);
    parentPort.postMessage({ value });
    for (const k of ["secret", "up", "down"]) value?.[k]?.fill(0);
  } catch {
    parentPort.postMessage({ failed: true });
  }
});
