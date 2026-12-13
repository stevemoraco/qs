-- Apply before serving the new API. Existing chats keep camera access off.
BEGIN;
ALTER TABLE users ADD COLUMN IF NOT EXISTS camera_guard_default boolean NOT NULL DEFAULT false;
ALTER TABLE rooms ADD COLUMN IF NOT EXISTS blind_names boolean NOT NULL DEFAULT true;
ALTER TABLE rooms ADD COLUMN IF NOT EXISTS hold_to_reveal boolean NOT NULL DEFAULT true;
ALTER TABLE rooms ADD COLUMN IF NOT EXISTS guard_minutes integer NOT NULL DEFAULT 0
  CHECK (guard_minutes BETWEEN -1 AND 10080);
COMMIT;
