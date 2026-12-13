import { boolean, pgTable, text, timestamp, uuid } from "drizzle-orm/pg-core";
import { createInsertSchema } from "drizzle-zod";
import { z } from "zod/v4";

export const usersTable = pgTable("users", {
  id: uuid("id").primaryKey().defaultRandom(),
  username: text("username").notNull().unique(),
  authHandleHash: text("auth_handle_hash").notNull().unique(),
  passwordHash: text("password_hash").notNull(),
  displayName: text("display_name"),
  cameraGuardDefault: boolean("camera_guard_default").notNull().default(false),
  avatarColor: text("avatar_color"),
  kemPublicKey: text("kem_public_key"),
  dsaPublicKey: text("dsa_public_key"),
  createdAt: timestamp("created_at", { withTimezone: true }).defaultNow().notNull(),
});

export const insertUserSchema = createInsertSchema(usersTable).omit({
  id: true,
  createdAt: true,
});
export type InsertUser = z.infer<typeof insertUserSchema>;
export type User = typeof usersTable.$inferSelect;
