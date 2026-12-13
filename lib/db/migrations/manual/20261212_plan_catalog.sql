BEGIN;
CREATE TABLE IF NOT EXISTS plan_catalog (
  id text PRIMARY KEY,
  usd_cents integer NOT NULL,
  is_default boolean NOT NULL,
  CONSTRAINT plan_catalog_v1 CHECK (
    (id = 'QS_YEAR_V1' AND usd_cents = 99700 AND is_default) OR
    (id = 'QS_MONTH_V1' AND usd_cents = 9900 AND NOT is_default)
  )
);
INSERT INTO plan_catalog (id, usd_cents, is_default)
VALUES ('QS_YEAR_V1', 99700, true), ('QS_MONTH_V1', 9900, false)
ON CONFLICT (id) DO NOTHING;
COMMIT;
