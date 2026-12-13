// Exercise the existing two-device API test without any external database.
import { mock } from "node:test";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { PGlite } from "@electric-sql/pglite";
import { drizzle } from "drizzle-orm/pglite";
import * as schema from "@workspace/db/schema";
const pg = new PGlite();
try {
  const sql = execFileSync(
    "./node_modules/.bin/drizzle-kit",
    ["export", "--dialect", "postgresql", "--schema", "./src/schema/index.ts"],
    { cwd: new URL("../lib/db/", import.meta.url), encoding: "utf8" },
  );
  await pg.exec(sql);
  await pg.exec(
    readFileSync(
      new URL(
        "../lib/db/migrations/manual/20261213_auth_v2.sql",
        import.meta.url,
      ),
      "utf8",
    ),
  );
  mock.module("@workspace/db", {
    exports: { ...schema, pool: pg, db: drizzle(pg, { schema }) },
  });
  process.env.QS_KEEP_SYNTHETIC_ROWS = "1";
  await import("./e2e-api-chat.ts");
} finally {
  await pg.close();
}
