// Exercise the production web bundle with synthetic fixtures. No listening port,
// external requests, real camera, account, database or cloud provider.
import { chromium } from "playwright-core";
import { ml_dsa87 } from "@noble/post-quantum/ml-dsa.js";
import assert from "node:assert/strict";
import { randomBytes } from "node:crypto";
import path from "node:path";
import { existsSync } from "node:fs";

const root = path.resolve(import.meta.dirname, "../artifacts/web/dist/public");
const browser = await chromium.launch({ executablePath: process.env.CHROME_BIN || "/usr/bin/google-chrome",
  args: ["--enable-unsafe-swiftshader"] });
const page = await browser.newPage({ serviceWorkers: "block" });
page.setDefaultTimeout(8000);
const test = name => page.getByTestId(name);
const me = { id: "synthetic", username: "sealed", cameraGuardDefault: false };
const rooms = [], messages = [], failures = [];
const marker = "synthetic-reveal-" + randomBytes(6).toString("hex");
let challenge, registered, bundle;
page.on("pageerror", () => failures.push("page error"));
await page.route("**/*", async route => {
  const req = route.request();
  const { origin, pathname: p } = new URL(req.url());
  if (origin !== "https://shield.invalid") return route.abort();
  if (!p.startsWith("/api/")) {
    const file = path.join(root, p);
    if (p.startsWith("/guard/") && !existsSync(file)) failures.push("missing camera asset");
    return route.fulfill({ path: existsSync(file) && p !== "/" ? file : path.join(root, "index.html") });
  }
  if (req.postData()?.includes(marker) || /privacy-debug|privacy-alert/.test(p)) failures.push("unexpected disclosure");
  const body = req.postDataJSON() || {};
  const json = data => route.fulfill({ json: data });
  if (p === "/api/auth/pq/challenge") {
    challenge = randomBytes(32).toString("hex");
    return json({ challenge });
  }
  if (p.startsWith("/api/auth/pq/")) {
    const action = p.split("/").at(-1);
    const register = action === "register";
    const transcript = JSON.stringify(["grp.chat/auth/v1", action, body.handle, challenge,
      ...(register ? [body.kemPublicKey, body.dsaPublicKey] : [])]);
    if (register) registered = body.publicKey;
    if (!challenge || registered !== body.publicKey || !ml_dsa87.verify(
        Buffer.from(body.signature, "base64"), Buffer.from(transcript), Buffer.from(registered, "base64"))) {
      failures.push("signature");
      return route.fulfill({status: 401});
    }
    challenge = undefined;
    return json({ token: randomBytes(32).toString("hex"), authHandle: "fixture" });
  }
  if (p === "/api/keys/upload") { bundle = body; Object.assign(me, body); return json({ ok: true }); }
  if (p.startsWith("/api/keys/")) return json({ bundles: [bundle] });
  if (p === "/api/auth/me") {
    if (req.method() === "PATCH") {
      me.cameraGuardDefault = body.enabled;
      return route.fulfill({ status: 204 });
    }
    return json(me);
  }
  if (p === "/api/rooms") {
    if (req.method() === "POST") {
      const room = { ...body, id: "room" + rooms.length, memberCount: 1, createdAt: new Date().toISOString() };
      rooms.push(room);
      return json(room);
    }
    return json(rooms);
  }
  if (p.endsWith("/members")) return json([me]);
  if (p.endsWith("/messages")) {
    if (req.method() === "POST") {
      const msg = { ...body, id: "first", senderId: me.id, roomId: "room0", createdAt: new Date().toISOString(), senderDsaPublicKey: bundle.dsaPublicKey };
      messages.push(msg);
      return json(msg);
    }
    return json(p.includes("/room0/") ? messages : []);
  }
  if (p.endsWith("/identity-codes")) return json([]);
  return json({});
});

await page.addInitScript(() => {
  window.cameraStarts = 0;
  window.cameraStops = 0;
  navigator.mediaDevices.getUserMedia = async options => {
    if (options.video.facingMode.exact !== "user" || options.audio) throw new Error();
    ++window.cameraStarts;
    const canvas = document.createElement("canvas");
    canvas.width = 320;
    canvas.height = 240;
    const context = canvas.getContext("2d");
    const draw = () => { context.fillStyle = "#777"; context.fillRect(0,0,320,240); };
    draw();
    const interval = setInterval(draw, 50);
    const stream = canvas.captureStream(20);
    const track = stream.getVideoTracks()[0];
    const stop = track.stop.bind(track);
    track.stop = () => { ++window.cameraStops; clearInterval(interval); stop(); };
    return stream;
  };
});
let stage = "registration";
try {
  await page.goto("https://shield.invalid/register");
  const phrase = randomBytes(24).toString("hex");
  await test("input-handle").fill("synthetic");
  await page.locator("input[type=password]").fill(phrase);
  await test("button-submit").click();
  await test("button-new-room").click();
  console.log("ok - browser registration signed a fresh ML-DSA-87 challenge");
  assert.ok(await page.evaluate(() => !document.cookie.includes("qs_last_handle")));
  stage = "defaults";
  const toggles = page.locator("fieldset input[type=checkbox]");
  assert.deepEqual(await toggles.evaluateAll(xs => xs.map(x => x.checked)), [true,true,true]);
  assert.equal(await test("camera-mode").inputValue(), "off");
  await test("button-create-room").click();
  await test("button-room-room0").click();
  assert.equal(rooms[0].ttlSeconds, 300);
  assert.equal(rooms[0].guardMinutes, 0);
  assert.equal(await page.evaluate(() => window.cameraStarts), 0);
  console.log("ok - new chat defaults and no camera request");
  stage = "send";
  await test("input-message").fill(marker);
  await test("button-send").click();
  const button = test("button-hold-reveal-first");
  await button.waitFor();
  stage = "hold";
  const canvas = button.locator("canvas");
  await button.hover();
  assert.ok(await canvas.isHidden());
  await page.mouse.down();
  await canvas.waitFor({state:"visible"});
  assert.ok(!await page.evaluate(m => document.documentElement.outerHTML.includes(m), marker));
  await page.mouse.up();
  assert.ok(await canvas.evaluate(c => c.hidden && c.width === 0 && c.height === 0));
  await button.hover();
  await page.mouse.down();
  await page.mouse.up();
  await page.waitForTimeout(300);
  assert.ok(await canvas.isHidden());
  console.log("ok - encrypted send, hold, DOM exclusion, release and cancelled decrypt");
  stage = "profile";
  await test("button-profile-settings").click();
  const pref = page.getByRole("checkbox", { name: /Default camera guard/ });
  await pref.click();
  await page.waitForFunction(() => document.querySelector('label input[type="checkbox"]:checked:not(:disabled)'));
  await test("button-close-profile").click();
  await test("button-new-room").click();
  assert.equal(await test("camera-mode").inputValue(), "forever");
  await test("camera-mode").selectOption("timed");
  await page.locator("fieldset input[type=number]").fill("0");
  assert.ok(await test("button-create-room").isDisabled());
  await page.locator("fieldset input[type=number]").fill("5");
  for (const toggle of await toggles.all()) await toggle.uncheck();
  await test("button-create-room").click();
  await test("button-room-room1").click();
  assert.equal(rooms[1].guardMinutes,5);
  assert.equal(rooms[1].ttlSeconds,null);
  assert.equal(rooms[1].blindNames,false);
  assert.equal(rooms[1].holdToReveal,false);
  assert.equal(rooms[0].guardMinutes,0);
  console.log("ok - account default, duration validation, per-chat overrides and existing-room isolation");
  stage = "camera";
  await page.waitForFunction(() => window.cameraStarts > 0);
  await page.getByText(/Position one face in view/).waitFor({timeout:15000});
  await test("button-room-room0").click();
  await page.waitForFunction(() => window.cameraStops === window.cameraStarts);
  console.log("ok - local face model rejects an empty frame and releases the camera on room change");
  stage = "blur";
  await button.hover();
  await page.mouse.down();
  await canvas.waitFor({state:"visible"});
  await page.evaluate(() => window.dispatchEvent(new Event("blur")));
  assert.ok(await canvas.evaluate(c => c.hidden && !c.width));
  await page.mouse.up();
  await page.locator("input[type=password]").fill(phrase);
  await test("button-unlock-privacy-shield").click();
  await test("button-unlock-privacy-shield").waitFor({state:"hidden"});
  console.log("ok - blur covers immediately and device reauthentication succeeds");
  stage = "pagehide";
  await button.hover();
  await page.mouse.down();
  await canvas.waitFor({state:"visible"});
  await page.evaluate(() => window.dispatchEvent(new Event("pagehide")));
  assert.ok(await canvas.evaluate(c => c.hidden && !c.width));
  await page.mouse.up();
  await page.locator("input[type=password]").fill(phrase);
  await test("button-unlock-privacy-shield").click();
  await test("button-unlock-privacy-shield").waitFor({state:"hidden"});
  console.log("ok - pagehide covers and locks without waiting for a timer");
  stage = "capture";
  await button.hover();
  await page.mouse.down();
  await canvas.waitFor({state:"visible"});
  await page.keyboard.press("PrintScreen");
  assert.ok(await canvas.evaluate(c => c.hidden && !c.width));
  await test("button-unlock-privacy-shield").waitFor();
  console.log("ok - screenshot shortcut clears the display and locks chat");
  stage = "billing disclosure";
  await page.goto("https://shield.invalid/checkout");
  await page.getByText("ALL SALES FINAL · NO REFUNDS").waitFor();
  await page.getByText(/There is no automatic debit/).waitFor();
  assert.equal(await page.locator("input:checked").inputValue(), "QS_YEAR_V1");
  assert.ok(await page.getByRole("radio", { name: /997/ }).isChecked());
  await page.getByRole("radio", { name: /99\/month/ }).check();
  assert.equal(await page.locator("input:checked").inputValue(), "QS_MON_V1");
  await page.getByRole("link", { name: "Subscription terms of service" }).click();
  await page.getByText("ALL SALES FINAL · NO REFUNDS").waitFor();
  assert.equal(await page.locator("form").count(), 0);
  console.log("ok - annual default, monthly selection and final-sale disclosure on both pages");
  assert.deepEqual(failures, []);
} catch (err) {
  console.error(err.name, err.stack?.match(/phase1-browser.mjs:\d+/)?.[0]);
  console.error("failed stage", stage, "page errors", failures.length);
  process.exitCode = 1;
} finally { await browser.close(); }
