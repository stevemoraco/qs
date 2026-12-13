# grp.chat SEO + social cards

- `pages.mjs` — single source of truth: every public route, its title/description/canonical, and its OG card copy.
- `og-generate.mjs` — renders `public/og/<slug>.png` (1200x630) from `pages.mjs`. Run from the repo root:
  `node artifacts/web/seo/og-generate.mjs` (uses `sharp`; fonts bundled in `fonts/`, SIL Open Font License: Inter, JetBrains Mono).
- `vite.config.ts` plugin `qs-seo-pages` stamps the home block into `index.html` and writes `dist/public/<route>.html`
  for every other page so link-preview crawlers (which do not run JS) see per-page tags.
- `.replit-artifact/artifact.toml` has exact rewrites (`/login` -> `/login.html`, ...) ahead of the SPA catch-all.

Add a page: add an entry to `SEO_PAGES`, run the generator, add a rewrite in artifact.toml, add it to `public/sitemap.xml` if indexable.
