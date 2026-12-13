#!/usr/bin/env node
// Renders the 1200x630 social cards for every page in pages.mjs into ../public/og/<slug>.png.
// Usage (from repo root):  node artifacts/web/seo/og-generate.mjs
// Needs `sharp` (librsvg). Fonts are bundled in ./fonts (Inter, JetBrains Mono — SIL OFL).
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { createRequire } from "node:module";
import { fileURLToPath } from "node:url";
import { SEO_PAGES } from "./pages.mjs";

const here = path.dirname(fileURLToPath(import.meta.url));
const outDir = process.env.OG_OUT_DIR || path.resolve(here, "../public/og");
const fontDir = path.resolve(here, "fonts");

// Point fontconfig at the bundled fonts before librsvg loads.
const fcFile = path.join(os.tmpdir(), "qs-og-fonts.conf");
fs.writeFileSync(fcFile, `<?xml version="1.0"?><!DOCTYPE fontconfig SYSTEM "fonts.dtd"><fontconfig><dir>${fontDir}</dir><cachedir>${path.join(os.tmpdir(), "qs-og-fc-cache")}</cachedir></fontconfig>`);
process.env.FONTCONFIG_FILE = fcFile;

function loadSharp() {
  const req = createRequire(import.meta.url);
  for (const base of [here, process.cwd(), path.resolve(here, "../../..")]) {
    try { return req(req.resolve("sharp", { paths: [base] })); } catch {}
  }
  // pnpm keeps sharp un-hoisted; fall back to the store copy.
  const store = path.resolve(here, "../../../node_modules/.pnpm");
  const hit = fs.existsSync(store) && fs.readdirSync(store).find((d) => /^sharp@/.test(d));
  if (hit) return req(path.join(store, hit, "node_modules/sharp"));
  throw new Error("sharp not found — run `pnpm add -D sharp` or `npm i sharp` where this script runs");
}

const C = { bg: "#050816", ink: "#f8fafc", mute: "#94a3b8", cyan: "#67e8f9", cyan2: "#0ea5e9", violet: "#a78bfa", line: "#12475c", panel: "#071426" };
const MONO = "JetBrains Mono, DejaVu Sans Mono, monospace";
const SANS = "Inter, DejaVu Sans, sans-serif";
const x = (s) => String(s).replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;");

// Deterministic PRNG so images are reproducible.
function rng(seed) { let s = seed >>> 0; return () => ((s = (s * 1664525 + 1013904223) >>> 0) / 4294967296); }

function lattice(seed) {
  const r = rng(seed); const pts = []; const out = [];
  for (let gy = 0; gy < 12; gy++) for (let gx = 0; gx < 22; gx++) {
    const px = 30 + gx * 56 + (gy % 2) * 28 + (r() - 0.5) * 8, py = 20 + gy * 56 + (r() - 0.5) * 8;
    pts.push([px, py]);
    out.push(`<circle cx="${px.toFixed(1)}" cy="${py.toFixed(1)}" r="1.6" fill="${C.cyan}" opacity="${(0.10 + r() * 0.16).toFixed(2)}"/>`);
  }
  for (let i = 0; i < 40; i++) {
    const a = pts[Math.floor(r() * pts.length)], b = pts.find((p) => Math.hypot(p[0] - a[0], p[1] - a[1]) < 80 && p !== a && r() > 0.5);
    if (b) out.push(`<line x1="${a[0].toFixed(1)}" y1="${a[1].toFixed(1)}" x2="${b[0].toFixed(1)}" y2="${b[1].toFixed(1)}" stroke="${C.cyan}" stroke-width="1" opacity="0.10"/>`);
  }
  return out.join("");
}

function hexStream(seed, y, opacity) {
  const r = rng(seed); let s = "";
  for (let i = 0; i < 96; i++) s += "0123456789abcdef"[Math.floor(r() * 16)] + (i % 4 === 3 ? " " : "");
  return `<text x="40" y="${y}" font-family="${MONO}" font-size="13" letter-spacing="2" fill="${C.cyan}" opacity="${opacity}">${s}</text>`;
}

const SHIELD = "M90 0C63 20 37 29 16 33V88C16 142 49 177 90 193C131 177 164 142 164 88V33C143 29 117 20 90 0Z";
function shieldMark(tx, ty, s, sw = 14) {
  return `<g transform="translate(${tx} ${ty}) scale(${s})"><path d="${SHIELD}" fill="#06111f" stroke="url(#cy)" stroke-width="${sw}"/>
  <path d="M90 63L58 86L70 131L122 86L110 131L58 86M90 63L122 86" stroke="${C.cyan}" stroke-width="5" stroke-linecap="round" stroke-linejoin="round" fill="none"/>
  ${[[90, 63], [58, 86], [122, 86], [70, 131], [110, 131]].map(([a, b]) => `<circle cx="${a}" cy="${b}" r="7" fill="${C.cyan}"/>`).join("")}</g>`;
}

const ART = {
  shield: () => `
    <circle cx="960" cy="300" r="190" fill="url(#halo)"/>
    <circle cx="960" cy="300" r="172" fill="none" stroke="${C.cyan}" stroke-opacity="0.18" stroke-width="1.5" stroke-dasharray="3 9"/>
    <circle cx="960" cy="300" r="214" fill="none" stroke="${C.violet}" stroke-opacity="0.16" stroke-width="1.5" stroke-dasharray="1 7"/>
    <g filter="url(#glow)">${shieldMark(960 - 90 * 1.45, 300 - 97 * 1.45, 1.45, 11)}</g>
    <g font-family="${MONO}" font-size="13" fill="${C.cyan}" opacity="0.75">
      <text x="1118" y="150">KEM-1024</text><text x="752" y="470">DSA-87</text><text x="1100" y="470">AES-256</text>
    </g>`,
  keypair: () => `
    <circle cx="960" cy="315" r="200" fill="url(#halo)"/>
    <g stroke="${C.cyan}" stroke-opacity="0.45" stroke-width="2" fill="none">
      <path d="M960 315 C 1010 250, 1050 220, 1090 200"/><path d="M960 315 C 1010 380, 1050 410, 1090 430"/><path d="M960 315 L 830 315"/>
    </g>
    <g filter="url(#glow)">
      <circle cx="960" cy="315" r="34" fill="#06111f" stroke="url(#cy)" stroke-width="6"/>
      <circle cx="960" cy="315" r="10" fill="${C.cyan}"/>
      ${key(1090, 200, C.cyan, "PUBLIC")}${key(1090, 430, C.violet, "SECRET")}
    </g>
    <g transform="translate(790 285)"><rect width="56" height="60" rx="10" fill="#06111f" stroke="${C.line}" stroke-width="2"/><rect x="10" y="12" width="36" height="22" rx="4" fill="none" stroke="${C.cyan}" stroke-width="2.5"/><circle cx="28" cy="46" r="4" fill="${C.cyan}"/></g>
    <text x="818" y="370" text-anchor="middle" font-family="${MONO}" font-size="12" fill="${C.mute}">DEVICE</text>`,
  chat: () => {
    const b = (y, w, right, txt, col) => `<g transform="translate(${right ? 1150 - w : 770} ${y})"><rect width="${w}" height="64" rx="18" fill="${right ? "#082234" : "#0b1224"}" stroke="${col}" stroke-opacity="0.55" stroke-width="2"/><text x="20" y="40" font-family="${MONO}" font-size="17" fill="${col}" letter-spacing="1">${txt}</text></g>`;
    return `
    <circle cx="960" cy="315" r="210" fill="url(#halo)"/>
    ${b(150, 300, false, "9f3a·c1e0·77b2·04dd", C.cyan)}
    ${b(236, 320, true, "e81f·2a90·bb3c·5f61", C.violet)}
    ${b(322, 280, false, "0c7d·f4a2·19e8·aa03", C.cyan)}
    <g transform="translate(1092 438)" filter="url(#glow)"><circle r="46" fill="#06111f" stroke="${C.line}" stroke-width="6"/>
      <circle r="46" fill="none" stroke="url(#cy)" stroke-width="6" stroke-linecap="round" stroke-dasharray="200 289" transform="rotate(-90)"/>
      <text y="7" text-anchor="middle" font-family="${MONO}" font-size="20" font-weight="700" fill="${C.ink}">14:59</text></g>
    <text x="1092" y="512" text-anchor="middle" font-family="${MONO}" font-size="12" letter-spacing="2" fill="${C.mute}">KEY EXPIRES</text>`;
  },
};
function key(cx, cy, col, label) {
  return `<g transform="translate(${cx} ${cy})"><circle r="26" fill="#06111f" stroke="${col}" stroke-width="6"/><circle r="8" fill="${col}"/>
    <path d="M24 0 H72 M54 0 V16 M66 0 V12" stroke="${col}" stroke-width="7" stroke-linecap="round"/>
    <text x="-26" y="52" font-family="${MONO}" font-size="12" letter-spacing="2" fill="${col}">${label}</text></g>`;
}

function card(page) {
  const o = page.og;
  if (o.sub.length > 64) throw new Error(`${page.slug}: og.sub is ${o.sub.length} chars; keep it <= 64 so it clears the artwork`);
  if (o.lines.some((l) => l.length > 22)) throw new Error(`${page.slug}: keep each og.lines entry <= 22 chars`);
  const seed = [...page.slug].reduce((a, ch) => a * 31 + ch.charCodeAt(0), 7);
  const urlLabel = "grp.chat" + (page.path === "/" ? "" : page.path);
  const lines = o.lines.map((ln, i) => `<text x="72" y="${238 + i * 74}" font-family="${SANS}" font-size="62" font-weight="800" letter-spacing="-1.5" fill="${o.accent.includes(i) ? "url(#hl)" : C.ink}">${x(ln)}</text>`).join("");
  const chips = ["ML-KEM-1024", "ML-DSA-87", "AES-256-GCM", "EXPIRY"];
  let cx = 72;
  const chipSvg = chips.map((c) => { const w = c.length * 9.6 + 30; const g = `<g transform="translate(${cx} 528)"><rect width="${w}" height="34" rx="17" fill="${C.panel}" stroke="${C.line}"/><text x="${w / 2}" y="22" text-anchor="middle" font-family="${MONO}" font-size="14" fill="${C.cyan}">${c}</text></g>`; cx += w + 10; return g; }).join("");
  return `<svg xmlns="http://www.w3.org/2000/svg" width="1200" height="630" viewBox="0 0 1200 630">
  <defs>
    <radialGradient id="g1" cx="85%" cy="18%" r="60%"><stop offset="0" stop-color="${C.cyan2}" stop-opacity="0.30"/><stop offset="1" stop-color="${C.bg}" stop-opacity="0"/></radialGradient>
    <radialGradient id="g2" cx="8%" cy="100%" r="55%"><stop offset="0" stop-color="#7c3aed" stop-opacity="0.26"/><stop offset="1" stop-color="${C.bg}" stop-opacity="0"/></radialGradient>
    <radialGradient id="halo" cx="50%" cy="50%" r="50%"><stop offset="0" stop-color="${C.cyan2}" stop-opacity="0.22"/><stop offset="0.6" stop-color="${C.cyan2}" stop-opacity="0.06"/><stop offset="1" stop-color="${C.bg}" stop-opacity="0"/></radialGradient>
    <linearGradient id="cy" x1="0" y1="0" x2="1" y2="1"><stop offset="0" stop-color="${C.cyan}"/><stop offset="1" stop-color="${C.cyan2}"/></linearGradient>
    <linearGradient id="hl" x1="0" y1="0" x2="1" y2="0"><stop offset="0" stop-color="${C.cyan}"/><stop offset="0.55" stop-color="#7dd3fc"/><stop offset="1" stop-color="${C.violet}"/></linearGradient>
    <filter id="glow" x="-50%" y="-50%" width="200%" height="200%"><feGaussianBlur stdDeviation="9" result="b"/><feMerge><feMergeNode in="b"/><feMergeNode in="SourceGraphic"/></feMerge></filter>
  </defs>
  <rect width="1200" height="630" fill="${C.bg}"/>
  <g>${lattice(seed)}</g>
  <rect width="1200" height="630" fill="url(#g1)"/><rect width="1200" height="630" fill="url(#g2)"/>
  ${hexStream(seed + 1, 612, 0.16)}
  <rect x="0" y="0" width="1200" height="4" fill="url(#hl)"/>
  ${/* TODO(DAT-166 logo): swap shieldMark for the new red+blue shield once DATA sends the chosen file */ ""}${shieldMark(72, 52, 0.27, 16)}
  <text x="128" y="86" font-family="${SANS}" font-size="30" font-weight="800" letter-spacing="-0.5" fill="${C.ink}">Quantum Group Chat</text>
  <text x="128" y="108" font-family="${MONO}" font-size="13" letter-spacing="3" fill="${C.mute}">GRP CHT · grp<tspan fill="${C.cyan}">.</tspan>chat</text>
  <g transform="translate(72 136)"><circle cx="6" cy="-5" r="5" fill="${C.cyan}"/><text x="20" y="0" font-family="${MONO}" font-size="16" font-weight="600" letter-spacing="4" fill="${C.cyan}">${x(o.eyebrow)}</text></g>
  ${lines}
  <text x="72" y="${238 + o.lines.length * 74 - 14}" font-family="${SANS}" font-size="20" fill="${C.mute}">${x(o.sub)}</text>
  ${chipSvg}
  ${ART[o.art]()}
  <text x="1128" y="560" text-anchor="end" font-family="${MONO}" font-size="18" fill="${C.ink}" opacity="0.9">${x(urlLabel)}</text>
</svg>`;
}

const sharp = loadSharp();
fs.mkdirSync(outDir, { recursive: true });
for (const page of SEO_PAGES) {
  const svg = card(page);
  if (process.env.OG_WRITE_SVG) fs.writeFileSync(path.join(outDir, `${page.slug}.svg`), svg);
  const file = path.join(outDir, `${page.slug}.png`);
  await sharp(Buffer.from(svg), { density: 72 }).resize(1200, 630).png({ compressionLevel: 9, palette: false }).toFile(file);
  const meta = await sharp(file).metadata();
  console.log(`${page.slug}.png ${meta.width}x${meta.height} ${fs.statSync(file).size} bytes`);
}
