export interface SeoPage {
  path: string;
  slug: string;
  title: string;
  description: string;
  robots?: string;
  og: { eyebrow: string; lines: string[]; accent: number[]; sub: string; art: "shield" | "keypair" | "chat"; alt: string };
}
export const SITE_ORIGIN: string;
export const SITE_NAME: string;
export const SEO_PAGES: SeoPage[];
export function pageUrl(page: SeoPage): string;
export function ogImageUrl(page: SeoPage): string;
export function seoHeadBlock(page: SeoPage): string;
export function applySeo(html: string, page: SeoPage): string;
