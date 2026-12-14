// Read-only UI release check. Never submit credentials or open a user profile.
import { chromium } from "playwright-core";

const origin = "https://grp.chat";
const headings = {
  "/login": "Sign in",
  "/register": "Create your account",
  "/enroll": "Add a passkey",
};
// A fresh browser has neither an authenticated session nor offline vault keys.
const redirects = ["/login/legacy", "/app"];
const browser = await chromium.launch({
  executablePath: process.env.CHROME_BIN,
});
try {
  await Promise.all(
    [...Object.keys(headings), ...redirects].map(async (path) => {
      const page = await browser.newPage({ serviceWorkers: "block" });
      page.setDefaultTimeout(10000);
      try {
        const response = await page.goto(origin + path, {
          waitUntil: "domcontentloaded",
        });
        if (!response?.ok()) throw Error();
        const expected = redirects.includes(path) ? "/login" : path;
        if (redirects.includes(path)) {
          await page.waitForURL(origin + expected);
        }
        await page.locator("form input").first().waitFor();
        const issues = [];
        if (page.url() !== origin + expected) issues.push("unexpected route");
        if (!(await page.getByRole("heading", {
          name: headings[expected],
          exact: true,
        }).isVisible()))
          issues.push("unexpected form");
        const form = page.locator("form").filter({
          has: page.getByRole("heading", { name: headings[expected], exact: true }),
        });
        const username = form.locator("input[name=handle]");
        if (!(await username.isVisible()) || !(await username.isEditable()))
          issues.push("username unavailable");
        const submit = form.getByRole("button", { name: "Continue", exact: true });
        if (!(await submit.isVisible()) || !(await submit.isEnabled()))
          issues.push("passkey action unavailable");
        if (
          await page
            .locator(
              [
                'input[type=password]',
                'input[name=phrase i]',
                'input[name=password i]',
                'input[autocomplete~="current-password" i]',
                'input[autocomplete~="new-password" i]',
                'a[href="/login/legacy"]',
              ].join(", "),
            )
            .count()
        )
          issues.push("legacy controls");
        const body = await page.locator("body").innerText();
        if (/device phrase|seed phrase|password/i.test(body))
          issues.push("legacy copy");
        if (!/passkey/i.test(body)) issues.push("missing passkey prompt");
        console.log(path, issues.join(", ") || "pass");
        if (issues.length) process.exitCode = 1;
      } catch {
        console.error(path, redirects.includes(path) && page.url() !== origin + "/login"
          ? "login redirect unverified"
          : "could not verify public form");
        process.exitCode = 1;
      } finally {
        await page.close();
      }
    }),
  );
} finally {
  await browser.close();
}
