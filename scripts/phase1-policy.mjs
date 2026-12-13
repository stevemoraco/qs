import test from "node:test";
import assert from "node:assert/strict";
import { guardDeadline, inspectFrame, viewerStatus } from "../artifacts/web/src/lib/on-device-vision.ts";
import { RevealSurface } from "../artifacts/web/src/lib/reveal.ts";

test("guard duration uses room creation time, rejecting malformed clocks", () => {
  const created = "2026-12-12T00:00:00Z";
  assert.equal(guardDeadline(0), 0);
  assert.equal(guardDeadline(-1), Infinity);
  assert.equal(guardDeadline(5, created), Date.parse(created) + 300000);
  assert.equal(guardDeadline(5, "invalid"), Infinity);
  assert.equal(guardDeadline(-2, created), Infinity);
});

test("multiple viewers and missing eye landmarks block reveal", () => {
  const face = {landmarks: [{x:0.4,y:0.3},{x:0.6,y:0.3}]};
  assert.ok(viewerStatus([]));
  assert.ok(viewerStatus([{landmarks: []}]));
  assert.equal(viewerStatus([face]), "");
  assert.equal(viewerStatus([face,face]), "Extra viewer");
});

test("synthetic bright ring and illumination jump trigger local warnings and wipe frames", () => {
  const pixels = new Uint8ClampedArray(16 * 16 * 4);
  pixels.fill(255, 4 * 136, 4 * 137);
  assert.ok(inspectFrame(pixels,16).lens);
  assert.ok(pixels.every(n => !n));
  pixels.fill(180);
  assert.ok(inspectFrame(pixels,16,100).flash);
  assert.ok(pixels.every(n => !n));
  assert.equal(inspectFrame(pixels,16,0).flash,false);
});

test("late and denied decrypt completions wipe without rendering", () => {
  const surface = new RevealSurface();
  const ticket = surface.begin();
  surface.cover();
  for (const [id,authorized] of [[ticket,true],[surface.begin(),false]]) {
    const bytes = Uint8Array.of(11,12,13);
    assert.equal(surface.paint(id,{},bytes,()=>authorized),false);
    assert.ok(bytes.every(n => !n));
  }
});

test("successful paint zeros the mutable bytes, release destroys the backing surface", () => {
  const surface = new RevealSurface();
  const bytes = Uint8Array.of(65,66);
  const context = {measureText:()=>({width:8}),fillText:()=>{}};
  const canvas = {isConnected:true,hidden:true,getContext:()=>context};
  globalThis.getComputedStyle = () => ({ color: "black" });
  try {
    assert.ok(surface.paint(surface.begin(),canvas,bytes,()=>true));
    assert.ok(bytes.every(n => !n));
    assert.ok(!canvas.hidden && canvas.width > 0);
    surface.cover();
    assert.ok(canvas.hidden && canvas.width === 0 && canvas.height === 0);
  } finally { delete globalThis.getComputedStyle; }
});
