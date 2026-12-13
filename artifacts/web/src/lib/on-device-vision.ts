import type { FaceDetection, Results } from "@mediapipe/face_detection";

export function guardDeadline(minutes: number | undefined, createdAt?: string): number {
  if (minutes === 0 || minutes === undefined) return 0;
  const start = Date.parse(createdAt ?? "");
  if (!Number.isInteger(minutes) || minutes < 1 || minutes > 10080 || !Number.isFinite(start)) return Infinity;
  return start + minutes * 60000;
}

// Detect a small bright reflection surrounded by a dark ring. This is a warning
// signal only. Glasses, reflections and low light can cause errors.
export function inspectFrame(pixels: Uint8ClampedArray, width: number, previous?: number) {
  const gray = new Uint8Array(pixels.length / 4);
  let total = 0;
  try {
    for (let i = 0; i < gray.length; i++) {
      const j = i * 4;
      gray[i] = (pixels[j] + pixels[j + 1] * 2 + pixels[j + 2]) >> 2;
      total += gray[i];
    }
    const mean = total / gray.length;
    let lens = false;
    for (let i = 3 * width; i < gray.length - 3 * width; ++i) {
      if (gray[i] < 238 || i % width < 3 || i % width >= width - 3) continue;
      if ([3, -3, 3 * width, -3 * width, 2 * width + 2, -2 * width - 2,
        2 * width - 2, -2 * width + 2].every(offset => gray[i + offset] < 65)) {
        lens = true;
        break;
      }
    }
    return { mean, lens, flash: previous !== undefined && mean - previous > 55 };
  } finally {
    pixels.fill(0);
    gray.fill(0);
  }
}

export function viewerStatus(faces: Results["detections"]) {
  if (faces.length > 1) return "Extra viewer";
  if (faces.length !== 1 || faces[0].landmarks.length < 2 ||
      !faces[0].landmarks.slice(0, 2).every(p => Number.isFinite(p.x) && Number.isFinite(p.y))) {
    return "Position one face in view";
  }
  return "";
}

// Load only bundled, same-origin runtime and model files. No frame serialization.
let library: Promise<typeof FaceDetection> | undefined;
function loadDetector() {
  return library ??= new Promise<typeof FaceDetection>((resolve, reject) => {
    const script = document.createElement("script");
    script.src = "/guard/face_detection.js";
    script.onload = () => resolve((window as unknown as { FaceDetection: typeof FaceDetection }).FaceDetection);
    script.onerror = () => { library = undefined; reject(new Error("Camera model unavailable")); };
    document.head.appendChild(script);
  });
}

export const freshnessMs = 1000;

// The callback receives only a local decision and the monotonic sample time.
export function startGuard(report: (reason: string, at: number) => void) {
  const video = document.createElement("video");
  video.muted = true;
  video.playsInline = true;
  const canvas = document.createElement("canvas");
  canvas.width = 160;
  canvas.height = 120;
  const ctx = canvas.getContext("2d", { willReadFrequently: true });
  let closed = false;
  let detector: FaceDetection | undefined;
  let stream: MediaStream | undefined;
  let watchdog = 0, timer = 0, scanTimer = 0;
  let lastSample = 0;
  let previous: number | undefined;

  function close() {
    if (closed) return;
    closed = true;
    clearTimeout(timer);
    clearInterval(scanTimer);
    clearInterval(watchdog);
    stream?.getTracks().forEach(track => track.stop());
    video.srcObject = null;
    canvas.width = 0;
    void detector?.close().catch(() => {});
  }
  function fail(reason: string) {
    if (closed) return;
    report(reason, 0);
    close();
  }
  async function run() {
    if (!ctx) throw new Error();
    stream = await navigator.mediaDevices.getUserMedia({ audio: false, video: { facingMode: { exact: "user" } } });
    if (closed) { stream.getTracks().forEach(track => track.stop()); return; }
    const track = stream.getVideoTracks()[0];
    track.onended = track.onmute = () => fail("Camera stopped");
    video.srcObject = stream;
    await video.play();
    if (closed) return;
    const Model = await loadDetector();
    if (closed) return;
    const model = detector = new Model({ locateFile: name => "/guard/" + name });
    model.setOptions({ model: "short", minDetectionConfidence: 0.55 });
    let decision = "";
    model.onResults(result => { decision = viewerStatus(result.detections); });
    await model.initialize();
    if (closed) return;
    lastSample = performance.now();
    watchdog = window.setInterval(() => {
      if (track.readyState !== "live" || track.muted || performance.now() - lastSample > freshnessMs) fail("Camera scan stalled");
    }, 100);
    scanTimer = window.setInterval(() => {
      try {
        ctx!.drawImage(video, 0, 0, canvas.width, canvas.height);
        const frame = inspectFrame(ctx!.getImageData(0, 0, canvas.width, canvas.height).data, canvas.width, previous);
        ctx!.clearRect(0, 0, canvas.width, canvas.height);
        previous = frame.mean;
        if (frame.flash || frame.lens) fail(frame.flash ? "Possible screenshot flash" : "Possible lens reflection");
      } catch { fail("Camera frame unavailable"); }
    }, 80);
    let lastTime = -1;
    async function check() {
      if (closed) return;
      if (video.currentTime !== lastTime) {
        lastTime = video.currentTime;
        const at = performance.now();
        decision = "No camera result";
        await model.send({ image: video });
        if (closed) return;
        if (performance.now() - at >= freshnessMs) return fail("Camera scan stalled");
        lastSample = at;
        report(decision, at);
      }
      timer = window.setTimeout(() => void check().catch(() => fail("Camera scan failed")), 150);
    }
    await check();
  }
  void run().catch(() => fail("Front camera or model unavailable"));
  return close;
}
