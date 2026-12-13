// Exercise the real pool scheduler with deterministic worker exits and time.
import { EventEmitter } from "node:events";
import { mock } from "node:test";
import assert from "node:assert/strict";

const spawned = [];
class Worker extends EventEmitter {
  constructor() {
    super();
    spawned.push(this);
  }
  ref() {}
  unref() {}
  postMessage(args) {
    this.args = args;
  }
}
mock.module("node:worker_threads", { exports: { Worker } });
const { pool } =
  await import("../artifacts/api-server/src/routes/auth-v2-pool.mjs");
mock.timers.enable({ apis: ["setTimeout"] });
try {
  const run = pool({}, 1);
  const first = assert.rejects(run("first"));
  const queued = assert.rejects(run("queued"));
  spawned[0].emit("exit", 1);
  await Promise.all([first, queued]);
  for (const delay of [100, 200, 400, 800, 1600, 3200, 6400, 10000, 10000]) {
    const before = spawned.length;
    mock.timers.tick(delay - 1);
    assert.equal(spawned.length, before);
    mock.timers.tick(1);
    assert.equal(spawned.length, before + 1);
    spawned.at(-1).emit("exit", 1);
  }
  mock.timers.tick(10000);
  const recovered = run("recovered");
  const current = spawned.at(-1);
  assert.deepEqual(current.args, ["recovered"]);
  current.emit("message", { value: 42 });
  assert.equal(await recovered, 42);
  current.emit("exit", 0);
  mock.timers.tick(100);
  assert.notEqual(current, spawned.at(-1));
  console.log("PASS worker replacement, capped backoff, recovery and reset");
} finally {
  mock.timers.reset();
}
