// Single source of truth for per-page SEO + social cards on grp.chat.
// Used by vite.config.ts (writes per-route HTML with the right <head>) and by
// og-generate.mjs (renders the 1200x630 social images into public/og/).
export const SITE_ORIGIN = "https://grp.chat";
export const SITE_NAME = "Quantum Group Chat";
export const SHORT_NAME = "GRP CHT";
export const SITE_KEYWORDS = "Quantum Group Chat, GRP CHT, grp.chat, post-quantum encrypted group chat, end-to-end encrypted messenger, ML-KEM-1024, ML-DSA-87, device sign-in, private group chat, expiring messages";

/** @typedef {{ path: string, slug: string, title: string, description: string, robots?: string,
 *   og: { eyebrow: string, lines: string[], accent: number[], sub: string, art: "shield"|"keypair"|"chat", alt: string } }} SeoPage */

/** @type {SeoPage[]} */
export const SEO_PAGES = [
  {
    path: "/",
    slug: "home",
    title: "Quantum Group Chat | Post-Quantum Encrypted Group Chat",
    description: "Quantum Group Chat (GRP CHT): post-quantum encrypted group chat with ML-KEM-1024 key exchange, ML-DSA-87 signatures, device sign-in, timed key expiry, and on-device screen protection.",
    og: {
      eyebrow: "POST-QUANTUM SECURE CHAT",
      lines: ["Messages that stay", "private after the", "quantum era arrives."],
      accent: [2],
      sub: "ML-KEM-1024 key exchange · ML-DSA-87 signatures · expiring keys",
      art: "shield",
      alt: "Quantum Group Chat (grp.chat) — post-quantum encrypted group chat",
    },
  },
  {
    path: "/login",
    slug: "login",
    title: "Sign in with your device phrase | Quantum Group Chat",
    description: "Use your original browser, handle and device phrase to sign in to Quantum Group Chat.",
    og: {
      eyebrow: "DEVICE SIGN-IN",
      lines: ["Your browser.", "Your handle.", "Your device phrase."],
      accent: [2],
      sub: "Your browser signs a fresh challenge for each sign-in.",
      art: "shield",
      alt: "Quantum Group Chat sign-in — device sign-in",
    },
  },
  {
    path: "/register",
    slug: "register",
    title: "Create your handle | Quantum Group Chat",
    description: "Claim a Quantum Group Chat handle. Your post-quantum key pair is generated on your device.",
    og: {
      eyebrow: "CREATE YOUR HANDLE",
      lines: ["Claim a handle.", "Your keys are born", "on your device."],
      accent: [1, 2],
      sub: "Post-quantum key pair generated locally · device sign-in",
      art: "keypair",
      alt: "Quantum Group Chat — create a handle; post-quantum keys generated on your device",
    },
  },
  {
    path: "/app",
    slug: "app",
    title: "Secure group rooms | Quantum Group Chat",
    description: "Quantum Group Chat: end-to-end post-quantum encrypted group rooms with timed message-key expiry and on-device privacy shield.",
    robots: "noindex, nofollow",
    og: {
      eyebrow: "END-TO-END ENCRYPTED ROOMS",
      lines: ["Choose who joins.", "Set an expiry.", "Hold to reveal."],
      accent: [1, 2],
      sub: "Per-message keys · timed expiry · on-device privacy shield",
      art: "chat",
      alt: "Quantum Group Chat secure rooms — encrypted messages with expiring keys",
    },
  },
];

export const pageUrl = (page) => SITE_ORIGIN + (page.path === "/" ? "/" : page.path);
export const ogImageUrl = (page) => `${SITE_ORIGIN}/og/${page.slug}.png`;

const esc = (s) => String(s).replace(/&/g, "&amp;").replace(/"/g, "&quot;").replace(/</g, "&lt;").replace(/>/g, "&gt;");

/** The <head> SEO block for one page (between <!-- seo:start --> and <!-- seo:end -->). */
export function seoHeadBlock(page) {
  const url = pageUrl(page);
  const img = ogImageUrl(page);
  return [
    `<title>${esc(page.title)}</title>`,
    `<meta name="description" content="${esc(page.description)}" />`,
    `<meta name="keywords" content="${esc(SITE_KEYWORDS)}" />`,
    `<meta name="application-name" content="${SHORT_NAME}" />`,
    `<meta name="apple-mobile-web-app-title" content="${SHORT_NAME}" />`,
    `<meta name="robots" content="${esc(page.robots ?? "index, follow")}" />`,
    `<link rel="canonical" href="${url}" />`,
    `<meta property="og:url" content="${url}" />`,
    `<meta property="og:type" content="website" />`,
    `<meta property="og:site_name" content="${SITE_NAME}" />`,
    `<meta property="og:title" content="${esc(page.title)}" />`,
    `<meta property="og:description" content="${esc(page.description)}" />`,
    `<meta property="og:image" content="${img}" />`,
    `<meta property="og:image:secure_url" content="${img}" />`,
    `<meta property="og:image:type" content="image/png" />`,
    `<meta property="og:image:width" content="1200" />`,
    `<meta property="og:image:height" content="630" />`,
    `<meta property="og:image:alt" content="${esc(page.og.alt)}" />`,
    `<meta property="og:locale" content="en_US" />`,
    `<meta name="twitter:card" content="summary_large_image" />`,
    `<meta name="twitter:title" content="${esc(page.title)}" />`,
    `<meta name="twitter:description" content="${esc(page.description)}" />`,
    `<meta name="twitter:image" content="${img}" />`,
    `<meta name="twitter:image:alt" content="${esc(page.og.alt)}" />`,
  ].map((l) => "    " + l).join("\n");
}

const SEO_BLOCK_RE = /<!-- seo:start -->[\s\S]*?<!-- seo:end -->/;
export function applySeo(html, page) {
  if (!SEO_BLOCK_RE.test(html)) throw new Error("index.html is missing the <!-- seo:start --> … <!-- seo:end --> block");
  return html.replace(SEO_BLOCK_RE, `<!-- seo:start -->\n${seoHeadBlock(page)}\n    <!-- seo:end -->`);
}
