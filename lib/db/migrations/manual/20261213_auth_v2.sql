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
COMMIT;
