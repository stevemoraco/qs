import { SEO_PAGES, applySeo } from "./seo/pages.mjs";
import { defineConfig, type Plugin } from "vite";
import react from "@vitejs/plugin-react";
import tailwindcss from "@tailwindcss/vite";
import path from "path";
import fs from "node:fs";
import { execSync } from "node:child_process";
import runtimeErrorOverlay from "@replit/vite-plugin-runtime-error-modal";

function seoPages(): Plugin {
  const home = SEO_PAGES.find((page) => page.path === "/");
  if (!home) throw new Error("seo/pages.mjs needs a \"/\" page");
  let outDir = "";
  return {
    name: "qs-seo-pages",
    configResolved(config) {
      outDir = config.build.outDir;
    },
    transformIndexHtml: {
      order: "pre",
      handler: (html) => applySeo(html, home),
    },
    writeBundle() {
      const indexFile = path.join(outDir, "index.html");
      if (!fs.existsSync(indexFile)) return;
      const html = fs.readFileSync(indexFile, "utf8");
      for (const page of SEO_PAGES) {
        if (page.path === "/") continue;
        // Flat <route>.html (not <route>/index.html): a directory makes the static host
        // 301 /login -> /login/, which then falls through to the SPA catch-all (home OG tags).
        const file = path.join(outDir, page.path.replace(/^\/+/, "") + ".html");
        fs.mkdirSync(path.dirname(file), { recursive: true });
        fs.writeFileSync(file, applySeo(html, page));
      }
    },
  };
}

const cameraDir = path.resolve(import.meta.dirname, "node_modules/@mediapipe/face_detection");
const cameraAssets = fs.readdirSync(cameraDir).filter(name => /\.(js|data|wasm|binarypb|tflite)$/.test(name));

const rawPort = process.env.PORT ?? "5173";

const port = Number(rawPort);

if (Number.isNaN(port) || port <= 0) {
  throw new Error(`Invalid PORT value: "${rawPort}"`);
}

const basePath = process.env.BASE_PATH ?? "/";
const apiProxyTarget = process.env.API_PROXY_TARGET ?? "http://localhost:8080";
const clientCommit = (() => {
  try {
    return execSync("git rev-parse --short HEAD", { cwd: path.resolve(import.meta.dirname, "..", ".."), encoding: "utf8" }).trim();
  } catch {
    return "unknown";
  }
})();

export default defineConfig({
  base: basePath,
  define: {
    __QS_CLIENT_COMMIT__: JSON.stringify(clientCommit),
  },
  plugins: [
    seoPages(),
    {
      name: "local-camera-assets",
      configureServer(server) {
        server.middlewares.use("/guard", (req, res, next) => {
          const name = req.url?.slice(1);
          if (!name || !cameraAssets.includes(name)) return next();
          res.setHeader("Content-Type", name.endsWith(".js") ? "text/javascript"
            : name.endsWith(".wasm") ? "application/wasm" : "application/octet-stream");
          res.end(fs.readFileSync(path.join(cameraDir, name)));
        });
      },
      generateBundle() {
        for (const file of cameraAssets) {
          this.emitFile({ type: "asset", fileName: "guard/" + file, source: fs.readFileSync(path.join(cameraDir, file)) });
        }
      },
    },
    react(),
    tailwindcss(),
    runtimeErrorOverlay(),
    ...(process.env.NODE_ENV !== "production" &&
    process.env.REPL_ID !== undefined
      ? [
          await import("@replit/vite-plugin-cartographer").then((m) =>
            m.cartographer({
              root: path.resolve(import.meta.dirname, ".."),
            }),
          ),
          await import("@replit/vite-plugin-dev-banner").then((m) =>
            m.devBanner(),
          ),
        ]
      : []),
  ],
  resolve: {
    alias: {
      "@": path.resolve(import.meta.dirname, "src"),
      "@assets": path.resolve(import.meta.dirname, "..", "..", "attached_assets"),
    },
    dedupe: ["react", "react-dom"],
  },
  root: path.resolve(import.meta.dirname),
  build: {
    outDir: path.resolve(import.meta.dirname, "dist/public"),
    emptyOutDir: true,
    rollupOptions: {
      output: {
        manualChunks(id) {
          if (!id.includes("node_modules")) return undefined;
          if (id.includes("/@noble/")) return "crypto-auth";
          if (id.includes("/react/") || id.includes("/react-dom/") || id.includes("/scheduler/")) return "react-vendor";
          if (id.includes("/@radix-ui/") || id.includes("/lucide-react/")) return "ui-vendor";
          if (id.includes("/@tanstack/")) return "query-vendor";
          return undefined;
        },
      },
    },
  },
  server: {
    port,
    strictPort: true,
    host: "0.0.0.0",
    allowedHosts: true,
    proxy: {
      "/api": {
        target: apiProxyTarget,
        changeOrigin: true,
      },
    },
    fs: {
      strict: true,
    },
  },
  preview: {
    port,
    host: "0.0.0.0",
    allowedHosts: true,
    proxy: {
      "/api": {
        target: apiProxyTarget,
        changeOrigin: true,
      },
    },
  },
});
