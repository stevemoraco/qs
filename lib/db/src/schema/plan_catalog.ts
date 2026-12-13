import { sql } from "drizzle-orm";
import { boolean, check, integer, pgTable, text } from "drizzle-orm/pg-core";

export const planCatalog = pgTable("plan_catalog", {
  id: text("id").primaryKey(),
  usdCents: integer("usd_cents").notNull(),
  isDefault: boolean("is_default").notNull(),
}, table => [
  check("plan_catalog_v1", sql`
    (${table.id} = 'QS_YEAR_V1' AND ${table.usdCents} = 99700 AND ${table.isDefault}) OR
    (${table.id} = 'QS_MONTH_V1' AND ${table.usdCents} = 9900 AND NOT ${table.isDefault})
  `),
]);
