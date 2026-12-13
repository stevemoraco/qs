BEGIN;
CREATE TABLE IF NOT EXISTS auth_v2_bundles (
  digest bytea PRIMARY KEY CHECK (octet_length(digest)=64),
  payload bytea NOT NULL CHECK (octet_length(payload)=1390869 AND sha512(payload)=digest)
);
CREATE TABLE IF NOT EXISTS auth_v2_manifests (
  device bytea PRIMARY KEY CHECK (octet_length(device)=32),
  account uuid NOT NULL REFERENCES users(id),
  generation bigint NOT NULL CHECK (generation>0),
  version smallint NOT NULL DEFAULT 2 CHECK (version=2),
  bundle bytea NOT NULL UNIQUE REFERENCES auth_v2_bundles(digest),
  certificate bytea NOT NULL,
  created_at timestamptz NOT NULL DEFAULT now(),
  UNIQUE(account,generation)
);
-- An absent row means legacy. Promotion is append-only and deliberately separate
-- from staging a manifest or exercising the handshake.
CREATE TABLE IF NOT EXISTS auth_v2_policy (
  account uuid PRIMARY KEY REFERENCES users(id),
  floor smallint NOT NULL CHECK (floor=2),
  generation bigint NOT NULL,
  FOREIGN KEY(account,generation) REFERENCES auth_v2_manifests(account,generation)
);
CREATE TABLE IF NOT EXISTS auth_v2_revocations (
  device bytea PRIMARY KEY REFERENCES auth_v2_manifests(device),
  revoked_at timestamptz NOT NULL DEFAULT now()
);
CREATE TABLE IF NOT EXISTS auth_v2_challenges (
  id bytea PRIMARY KEY CHECK (octet_length(id)=32),
  device bytea NOT NULL REFERENCES auth_v2_manifests(device),
  transcript bytea NOT NULL CHECK (octet_length(transcript)=64),
  expires_at timestamptz NOT NULL,
  consumed_at timestamptz
);
CREATE OR REPLACE FUNCTION auth_v2_guard() RETURNS trigger LANGUAGE plpgsql AS $$
BEGIN
  IF TG_OP='UPDATE' AND TG_TABLE_NAME='auth_v2_challenges' THEN
    IF OLD.consumed_at IS NULL AND NEW.consumed_at IS NOT NULL
       AND (to_jsonb(NEW)-'consumed_at')=(to_jsonb(OLD)-'consumed_at') THEN RETURN NEW; END IF;
  ELSIF TG_OP='UPDATE' AND TG_TABLE_NAME='auth_v2_policy' THEN
    IF NEW.account=OLD.account AND NEW.generation>OLD.generation AND NEW.floor>=OLD.floor THEN RETURN NEW; END IF;
  END IF;
  RAISE EXCEPTION 'immutable authentication record';
END $$;
DO $$
DECLARE t text;
BEGIN
  FOREACH t IN ARRAY ARRAY['auth_v2_bundles','auth_v2_manifests','auth_v2_policy','auth_v2_revocations','auth_v2_challenges'] LOOP
    EXECUTE format('CREATE OR REPLACE TRIGGER immutable BEFORE UPDATE OR DELETE ON %I FOR EACH ROW EXECUTE FUNCTION auth_v2_guard()',t);
  END LOOP;
END $$;
-- Upgrade an existing staging schema without replacing any records.
DO $$ BEGIN
 IF NOT EXISTS (SELECT FROM pg_constraint WHERE conrelid='auth_v2_manifests'::regclass AND conname='auth_v2_certificate_length') THEN
   ALTER TABLE auth_v2_manifests ADD CONSTRAINT auth_v2_certificate_length CHECK (octet_length(certificate)=211398);
 END IF;
END $$;
ALTER TABLE sessions ADD COLUMN IF NOT EXISTS auth_version smallint NOT NULL DEFAULT 1 CHECK (auth_version IN (1,2));
ALTER TABLE sessions ADD COLUMN IF NOT EXISTS auth_v2_device bytea REFERENCES auth_v2_manifests(device);
CREATE INDEX IF NOT EXISTS sessions_v2_device ON sessions(auth_v2_device) WHERE auth_version=2;
CREATE TABLE IF NOT EXISTS auth_v2_exchange (
 id bytea PRIMARY KEY REFERENCES auth_v2_challenges(id),
 pending bytea, confirmation bytea,
 CHECK (pending IS NULL OR octet_length(pending)=92),
 CHECK (confirmation IS NULL OR octet_length(confirmation)=156)
);
CREATE TABLE IF NOT EXISTS auth_v2_limits (
 bucket bytea PRIMARY KEY, period bigint NOT NULL, hits integer NOT NULL
);
CREATE TABLE IF NOT EXISTS auth_v2_encrypted_vaults (
 device bytea PRIMARY KEY REFERENCES auth_v2_manifests(device),
 lookup text NOT NULL,
 locator bytea NOT NULL CHECK (octet_length(locator)=32),
 salt_version smallint NOT NULL DEFAULT 1 CHECK (salt_version=1),
 sealed bytea NOT NULL CHECK (octet_length(sealed)=85760),
 UNIQUE(lookup, locator)
);
-- One authenticated envelope for the service signing root, leaf and state key.
CREATE TABLE IF NOT EXISTS auth_v2_custody (
 singleton boolean PRIMARY KEY DEFAULT true CHECK (singleton),
 salt bytea NOT NULL CHECK (octet_length(salt)=32),
 sealed bytea NOT NULL CHECK (octet_length(sealed)>28)
);
COMMIT;
