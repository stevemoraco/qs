import { PGlite } from "@electric-sql/pglite";
import { readFile } from "node:fs/promises";
import assert from "node:assert/strict";
import { plans } from "../artifacts/web/src/lib/plans.ts";

const db = new PGlite();
try {
  assert.deepEqual(plans.map(p => [p.id, p.usdCents, p.isDefault]), [
    ["QS_YEAR_V1", 99700, true], ["QS_MON_V1", 9900, false],
  ]);
  await db.exec(`
    CREATE TABLE users (id integer PRIMARY KEY);
    CREATE TABLE rooms (id integer PRIMARY KEY);
    INSERT INTO users VALUES (1);
    INSERT INTO rooms VALUES (1);
  `);
  for (const file of ["chat_security", "plan_catalog"]) {
    const sql = await readFile(new URL("../lib/db/migrations/manual/20261212_" + file + ".sql", import.meta.url), "utf8");
    await db.exec(sql);
    await db.exec(sql);
  }
  assert.deepEqual((await db.query("SELECT * FROM users")).rows, [{id:1,camera_guard_default:false}]);
  assert.deepEqual((await db.query("SELECT * FROM rooms")).rows, [{id:1,blind_names:true,hold_to_reveal:true,guard_minutes:0}]);
  await db.exec("UPDATE users SET camera_guard_default = true WHERE id = 1");
  assert.equal((await db.query("SELECT guard_minutes FROM rooms")).rows[0].guard_minutes,0);
  assert.deepEqual((await db.query('SELECT id, usd_cents AS "usdCents", is_default AS "isDefault" FROM plan_catalog ORDER BY is_default DESC')).rows,
    plans.map(({id,usdCents,isDefault}) => ({id,usdCents,isDefault})));
  console.log("ok - both migrations replay safely, preserve fixture rows and match the fixed annual-default catalog");
} finally { await db.close(); }
