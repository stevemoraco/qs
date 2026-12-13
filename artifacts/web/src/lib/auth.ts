import { sha256 } from "@noble/hashes/sha2.js";
const TOKEN_KEY = "qs_token";
const AUTH_HANDLE_KEY = "qs_auth_handle";
const LAST_HANDLE_KEY = "qs_last_handle";
const TOKEN_COOKIE = "qs_token";
const AUTH_HANDLE_COOKIE = "qs_auth_handle";
const LAST_HANDLE_COOKIE = "qs_last_handle";
const DEVICE_PASSCODE_KEY = "qs_device_passcode";
const FRESH_LOGIN_VERIFIED_UNTIL_KEY = "qs_fresh_login_verified_until";
const KEM_SK_KEY = "qs_kem_sk";
const DSA_SK_KEY = "qs_dsa_sk";
const KEM_PK_KEY = "qs_kem_pk";
const DSA_PK_KEY = "qs_dsa_pk";
const HISTORICAL_KEYRING_KEY = "qs_historical_keyring_v1";
const KEY_DB_NAME = "quantumshield-keyring";
const KEY_DB_STORE = "keys";
const KEY_DB_VERSION = 1;
const PRIVATE_KEY_CACHE_MS = 2 * 60 * 1000;

const privateKeyCache = new Map<string, { value: Uint8Array; expiresAt: number }>();

type HistoricalKeyPair = {
  kemSecretKey: string;
  kemPublicKey: string;
  dsaSecretKey: string;
  dsaPublicKey: string;
  storedAt: string;
};

function isPrivateKey(key: string): boolean {
  return key === KEM_SK_KEY || key === DSA_SK_KEY;
}

function cachePrivateKey(key: string, value: Uint8Array): Uint8Array {
  const previous = privateKeyCache.get(key);
  previous?.value.fill(0);
  const copy = new Uint8Array(value);
  privateKeyCache.set(key, { value: copy, expiresAt: Date.now() + PRIVATE_KEY_CACHE_MS });
  return new Uint8Array(copy);
}

function getCachedPrivateKey(key: string): Uint8Array | null {
  const cached = privateKeyCache.get(key);
  if (!cached) return null;
  if (cached.expiresAt <= Date.now()) {
    cached.value.fill(0);
    privateKeyCache.delete(key);
    return null;
  }
  cached.expiresAt = Date.now() + PRIVATE_KEY_CACHE_MS;
  return new Uint8Array(cached.value);
}

function clearPrivateKeyCache(): void {
  for (const cached of privateKeyCache.values()) cached.value.fill(0);
  privateKeyCache.clear();
}

function isSessionOnlyValue(key: string): boolean {
  return key === TOKEN_KEY || key === AUTH_HANDLE_KEY;
}

function bytesToBase64(bytes: Uint8Array): string {
  let value = "";
  for (const byte of bytes) value += String.fromCharCode(byte);
  return btoa(value);
}

function base64ToBytes(value: string): Uint8Array {
  return Uint8Array.from(atob(value), (c) => c.charCodeAt(0));
}

function bytesToHex(bytes: Uint8Array): string {
  return Array.from(bytes, (byte) => byte.toString(16).padStart(2, "0")).join("");
}

export function normalizeIdentityHandle(value: string): string {
  return value.trim().replace(/^[@#]+/, "").toLowerCase();
}

export function identityDigest(value: string): string {
  const normalized = normalizeIdentityHandle(value);
  if (/^[a-f0-9]{64}$/.test(normalized)) return normalized;
  const input = new TextEncoder().encode(`quantumshield-identity-v1:${normalized}`);
  return bytesToHex(sha256(input));
}

export async function hashIdentityCode(value: string): Promise<string> {
  return identityDigest(value);
}

function getCookie(name: string): string | null {
  if (typeof document === "undefined") return null;
  const prefix = `${name}=`;
  const value = document.cookie
    .split("; ")
    .find((part) => part.startsWith(prefix))
    ?.slice(prefix.length);
  return value ? decodeURIComponent(value) : null;
}

function clearCookie(name: string): void {
  if (typeof document === "undefined") return;
  const secure = window.location.protocol === "https:" ? "; Secure" : "";
  document.cookie = `${name}=; Max-Age=0; Path=/; SameSite=Lax${secure}`;
}

function getPersistentValue(key: string, cookieName: string): string | null {
  if (isSessionOnlyValue(key)) {
    const sessionValue = sessionStorage.getItem(key);
    if (sessionValue) return sessionValue;
  }
  const localValue = localStorage.getItem(key);
  if (localValue) {
    if (isSessionOnlyValue(key)) {
      sessionStorage.setItem(key, localValue);
      localStorage.removeItem(key);
    }
    return localValue;
  }
  const cookieValue = getCookie(cookieName);
  if (cookieValue) {
    if (isSessionOnlyValue(key)) {
      sessionStorage.setItem(key, cookieValue);
      clearCookie(cookieName);
    } else {
      localStorage.setItem(key, cookieValue);
    }
  }
  return cookieValue;
}

function setPersistentValue(key: string, cookieName: string, value: string): void {
  if (isSessionOnlyValue(key)) {
    sessionStorage.setItem(key, value);
    localStorage.removeItem(key);
    clearCookie(cookieName);
  } else {
    localStorage.setItem(key, value);
    clearCookie(cookieName);
  }
}

function clearPersistentValue(key: string, cookieName: string): void {
  sessionStorage.removeItem(key);
  localStorage.removeItem(key);
  clearCookie(cookieName);
}

export function getToken(): string | null {
  return getPersistentValue(TOKEN_KEY, TOKEN_COOKIE);
}

export function setToken(token: string): void {
  setPersistentValue(TOKEN_KEY, TOKEN_COOKIE, token);
}

export function getAuthHandle(): string | null {
  return getPersistentValue(AUTH_HANDLE_KEY, AUTH_HANDLE_COOKIE);
}

export function setAuthHandle(authHandle: string): void {
  setPersistentValue(AUTH_HANDLE_KEY, AUTH_HANDLE_COOKIE, authHandle);
}

// Readable labels must never ride along in HTTP cookies. The sign-in page
// asks again after a reload. Existing profile data is not a login credential.
let lastHandle: string | null = null;
const localLabels = new Map<string, string>();
if (typeof document !== "undefined") clearCookie(LAST_HANDLE_COOKIE);

export function getLastHandle(): string | null { return lastHandle; }

export function setLastHandle(handle: string): void {
  lastHandle = normalizeIdentityHandle(handle);
}

export function rememberUnsealedHandle(codeId: string, handle: string): void {
  const normalized = normalizeIdentityHandle(handle);
  if (codeId && normalized && !/^[a-f0-9]{64}$/.test(normalized)) localLabels.set(codeId, normalized);
}

export function getUnsealedHandleLabels(): Record<string, string> {
  return Object.fromEntries(localLabels);
}

export function markFreshLoginVerified(durationMs = 15000): void {
  sessionStorage.setItem(FRESH_LOGIN_VERIFIED_UNTIL_KEY, String(Date.now() + durationMs));
}

export function isFreshLoginVerificationValid(): boolean {
  const until = Number(sessionStorage.getItem(FRESH_LOGIN_VERIFIED_UNTIL_KEY) ?? "0");
  if (until > Date.now()) return true;
  sessionStorage.removeItem(FRESH_LOGIN_VERIFIED_UNTIL_KEY);
  return false;
}

export function generateDevicePasscode(): string {
  const bytes = new Uint8Array(32);
  crypto.getRandomValues(bytes);
  return Array.from(bytes, (b) => b.toString(16).padStart(2, "0")).join("");
}

// V2 has its own encrypted vault. Never write its private keys into the
// legacy keyring or hydrate an unrelated v1 account over the active keys.
const V2_ACTIVE = "qs.v2.active";
let unlockedThisPage = false;
export function vaultReloaded() { return !unlockedThisPage && vaultNeedsUnlock(); }
let activeVault: Map<string, Uint8Array> | undefined;
export function useVaultKeys(kemSk: Uint8Array, kemPk: Uint8Array, dsaSk: Uint8Array, dsaPk: Uint8Array) {
  lockVault();
  sessionStorage.setItem(V2_ACTIVE, "1");
  unlockedThisPage = true;
  activeVault = new Map([
    [KEM_SK_KEY, kemSk.slice()], [KEM_PK_KEY, kemPk.slice()],
    [DSA_SK_KEY, dsaSk.slice()], [DSA_PK_KEY, dsaPk.slice()],
  ]);
}
export function vaultNeedsUnlock() {
  return sessionStorage.getItem(V2_ACTIVE) === "1" && !activeVault;
}
export function clearToken(): void {
  lockVault();
  sessionStorage.removeItem(V2_ACTIVE);
  lastHandle = null;
  localLabels.clear();
  clearPersistentValue(TOKEN_KEY, TOKEN_COOKIE);
}

export function lockVault(): void {
  for (const bytes of activeVault?.values() ?? []) bytes.fill(0);
  activeVault = undefined;
  clearEphemeralSecrets();
}

export function clearEphemeralSecrets(): void {
  clearPrivateKeyCache();
}

export function isAuthenticated(): boolean {
  return !!getToken();
}

export function storeKeyPair(
  kemSk: Uint8Array,
  kemPk: Uint8Array,
  dsaSk: Uint8Array,
  dsaPk: Uint8Array
): void {
  const previous = getLocalKeyPair();
  void preserveKeyPairForHistory(previous);
  localStorage.setItem(KEM_PK_KEY, bytesToBase64(kemPk));
  localStorage.setItem(DSA_PK_KEY, bytesToBase64(dsaPk));
  localStorage.removeItem(KEM_SK_KEY);
  localStorage.removeItem(DSA_SK_KEY);
  cachePrivateKey(KEM_SK_KEY, kemSk);
  cachePrivateKey(DSA_SK_KEY, dsaSk);
  void storeKeyPairInIndexedDb({
    [KEM_SK_KEY]: bytesToBase64(kemSk),
    [KEM_PK_KEY]: bytesToBase64(kemPk),
    [DSA_SK_KEY]: bytesToBase64(dsaSk),
    [DSA_PK_KEY]: bytesToBase64(dsaPk),
  });
}

async function preserveKeyPairForHistory(current: {
  kemSecretKey: Uint8Array | null;
  kemPublicKey: Uint8Array | null;
  dsaSecretKey: Uint8Array | null;
  dsaPublicKey: Uint8Array | null;
}): Promise<void> {
  try {
    if (!current.kemSecretKey || !current.kemPublicKey || !current.dsaSecretKey || !current.dsaPublicKey) return;
    const entry: HistoricalKeyPair = {
      kemSecretKey: bytesToBase64(current.kemSecretKey),
      kemPublicKey: bytesToBase64(current.kemPublicKey),
      dsaSecretKey: bytesToBase64(current.dsaSecretKey),
      dsaPublicKey: bytesToBase64(current.dsaPublicKey),
      storedAt: new Date().toISOString(),
    };
    const history = await readHistoricalKeyPairs();
    if (!history.some((item) => item.kemPublicKey === entry.kemPublicKey && item.dsaPublicKey === entry.dsaPublicKey)) {
      history.push(entry);
      await storeValueInIndexedDb(HISTORICAL_KEYRING_KEY, JSON.stringify(history.slice(-8)));
    }
  } finally {
    current.kemSecretKey?.fill(0);
    current.dsaSecretKey?.fill(0);
  }
}

export function getKemPublicKey(): string | null {
  if (activeVault) return bytesToBase64(activeVault.get(KEM_PK_KEY)!);
  if (vaultNeedsUnlock()) return null;
  return localStorage.getItem(KEM_PK_KEY);
}

export function getDsaPublicKey(): string | null {
  if (activeVault) return bytesToBase64(activeVault.get(DSA_PK_KEY)!);
  if (vaultNeedsUnlock()) return null;
  return localStorage.getItem(DSA_PK_KEY);
}

export async function getDsaPublicKeysAsync(): Promise<string[]> {
  await hydrateKeyPairFromIndexedDb();
  const keys: string[] = [];
  const current = getDsaPublicKey();
  if (current) keys.push(current);
  for (const historical of await readHistoricalKeyPairs()) {
    if (historical.dsaPublicKey && !keys.includes(historical.dsaPublicKey)) keys.push(historical.dsaPublicKey);
  }
  return keys;
}

export function getLocalKeyPair(): {
  kemSecretKey: Uint8Array | null;
  kemPublicKey: Uint8Array | null;
  dsaSecretKey: Uint8Array | null;
  dsaPublicKey: Uint8Array | null;
} {
  return {
    kemSecretKey: getStoredBytes(KEM_SK_KEY),
    kemPublicKey: getStoredBytes(KEM_PK_KEY),
    dsaSecretKey: getStoredBytes(DSA_SK_KEY),
    dsaPublicKey: getStoredBytes(DSA_PK_KEY),
  };
}

export async function getLocalKeyPairAsync(): Promise<{
  kemSecretKey: Uint8Array | null;
  kemPublicKey: Uint8Array | null;
  dsaSecretKey: Uint8Array | null;
  dsaPublicKey: Uint8Array | null;
}> {
  await hydrateKeyPairFromIndexedDb();
  return getLocalKeyPair();
}

export function getKemSecretKey(): Uint8Array | null {
  return getStoredBytes(KEM_SK_KEY);
}

export async function getKemSecretKeyAsync(): Promise<Uint8Array | null> {
  return getKemSecretKey() ?? (await getStoredBytesAsync(KEM_SK_KEY));
}

export async function getKemSecretKeysAsync(): Promise<Uint8Array[]> {
  const keys: Uint8Array[] = [];
  const current = await getKemSecretKeyAsync();
  if (current) keys.push(current);
  for (const historical of await readHistoricalKeyPairs()) {
    try {
      const key = base64ToBytes(historical.kemSecretKey);
      if (!keys.some((existing) => bytesToBase64(existing) === historical.kemSecretKey)) keys.push(key);
      else key.fill(0);
    } catch {
      // Skip malformed historical key records.
    }
  }
  return keys;
}

export function getDsaSecretKey(): Uint8Array | null {
  return getStoredBytes(DSA_SK_KEY);
}

function getStoredBytes(key: string): Uint8Array | null {
  if (activeVault) return activeVault.get(key)?.slice() ?? null;
  if (vaultNeedsUnlock()) return null;
  if (isPrivateKey(key)) {
    const cached = getCachedPrivateKey(key);
    if (cached) return cached;
  }
  const v = localStorage.getItem(key);
  if (!v) return null;
  const bytes = base64ToBytes(v);
  if (!isPrivateKey(key)) return bytes;
  localStorage.removeItem(key);
  return cachePrivateKey(key, bytes);
}

async function getStoredBytesAsync(key: string): Promise<Uint8Array | null> {
  const existing = getStoredBytes(key);
  if (existing) return existing;
  await hydrateKeyPairFromIndexedDb();
  return getStoredBytes(key);
}

function openKeyDb(): Promise<IDBDatabase | null> {
  if (typeof indexedDB === "undefined") return Promise.resolve(null);
  return new Promise((resolve) => {
    const req = indexedDB.open(KEY_DB_NAME, KEY_DB_VERSION);
    req.onupgradeneeded = () => {
      req.result.createObjectStore(KEY_DB_STORE);
    };
    let blocked = false;
    req.onblocked = () => {
      blocked = true;
      resolve(null);
    };
    req.onsuccess = () => {
      if (blocked) req.result.close();
      else resolve(req.result);
    };
    req.onerror = () => resolve(null);
  });
}

async function storeKeyPairInIndexedDb(values: Record<string, string>): Promise<void> {
  const db = await openKeyDb();
  if (!db) return;
  await new Promise<void>((resolve) => {
    const tx = db.transaction(KEY_DB_STORE, "readwrite");
    for (const [key, value] of Object.entries(values)) tx.objectStore(KEY_DB_STORE).put(value, key);
    tx.oncomplete = () => resolve();
    tx.onerror = () => resolve();
    tx.onabort = () => resolve();
  });
  db.close();
}

async function storeValueInIndexedDb(key: string, value: string): Promise<void> {
  const db = await openKeyDb();
  if (!db) return;
  await new Promise<void>((resolve) => {
    const tx = db.transaction(KEY_DB_STORE, "readwrite");
    tx.objectStore(KEY_DB_STORE).put(value, key);
    tx.oncomplete = () => resolve();
    tx.onerror = () => resolve();
    tx.onabort = () => resolve();
  });
  db.close();
}

async function getValueFromIndexedDb(key: string): Promise<string | null> {
  const db = await openKeyDb();
  if (!db) return null;
  const value = await new Promise<string | null>((resolve) => {
    const tx = db.transaction(KEY_DB_STORE, "readonly");
    const req = tx.objectStore(KEY_DB_STORE).get(key);
    req.onsuccess = () => resolve(typeof req.result === "string" ? req.result : null);
    req.onerror = () => resolve(null);
    tx.onerror = () => resolve(null);
    tx.onabort = () => resolve(null);
  });
  db.close();
  return value;
}

async function readHistoricalKeyPairs(): Promise<HistoricalKeyPair[]> {
  if (vaultNeedsUnlock() || (activeVault && localStorage.getItem(DSA_PK_KEY) !== getDsaPublicKey())) return [];
  try {
    const raw = await getValueFromIndexedDb(HISTORICAL_KEYRING_KEY);
    const parsed = raw ? JSON.parse(raw) : [];
    if (!Array.isArray(parsed)) return [];
    return parsed.filter((item): item is HistoricalKeyPair => (
      !!item &&
      typeof item.kemSecretKey === "string" &&
      typeof item.kemPublicKey === "string" &&
      typeof item.dsaSecretKey === "string" &&
      typeof item.dsaPublicKey === "string" &&
      typeof item.storedAt === "string"
    ));
  } catch {
    return [];
  }
}

async function deletePrivateKeysFromIndexedDb(): Promise<void> {
  const db = await openKeyDb();
  if (!db) return;
  await new Promise<void>((resolve) => {
    const tx = db.transaction(KEY_DB_STORE, "readwrite");
    tx.objectStore(KEY_DB_STORE).delete(KEM_SK_KEY);
    tx.objectStore(KEY_DB_STORE).delete(DSA_SK_KEY);
    tx.oncomplete = () => resolve();
    tx.onerror = () => resolve();
    tx.onabort = () => resolve();
  });
  db.close();
}

export async function hydrateKeyPairFromIndexedDb(): Promise<boolean> {
  if (activeVault || vaultNeedsUnlock()) return !!activeVault;
  const db = await openKeyDb();
  if (!db) return false;
  const keys = [KEM_SK_KEY, KEM_PK_KEY, DSA_SK_KEY, DSA_PK_KEY];
  const values = await new Promise<Record<string, string>>((resolve) => {
    const tx = db.transaction(KEY_DB_STORE, "readonly");
    const store = tx.objectStore(KEY_DB_STORE);
    const found: Record<string, string> = {};
    for (const key of keys) {
      const req = store.get(key);
      req.onsuccess = () => {
        if (typeof req.result === "string" && req.result.length > 0) found[key] = req.result;
      };
    }
    tx.oncomplete = () => resolve(found);
    tx.onerror = () => resolve(found);
    tx.onabort = () => resolve(found);
  });
  db.close();

  let hydrated = false;
  const hasCompleteIndexedDbKeyPair = keys.every((key) => !!values[key]);
  for (const key of keys) {
    if (isPrivateKey(key) && values[key]) {
      localStorage.removeItem(key);
      cachePrivateKey(key, base64ToBytes(values[key]));
      hydrated = true;
    } else if (values[key] && (hasCompleteIndexedDbKeyPair || !localStorage.getItem(key))) {
      localStorage.setItem(key, values[key]);
      hydrated = true;
    }
  }
  return hydrated;
}

export function clearAll(): void {
  clearToken();
  lastHandle = null;
  localLabels.clear();
  clearPersistentValue(TOKEN_KEY, TOKEN_COOKIE);
  clearPersistentValue(AUTH_HANDLE_KEY, AUTH_HANDLE_COOKIE);
  clearPersistentValue(LAST_HANDLE_KEY, LAST_HANDLE_COOKIE);
  localStorage.removeItem(DEVICE_PASSCODE_KEY);
  localStorage.removeItem(KEM_SK_KEY);
  localStorage.removeItem(KEM_PK_KEY);
  localStorage.removeItem(DSA_SK_KEY);
  localStorage.removeItem(DSA_PK_KEY);
  clearPrivateKeyCache();
  if (typeof indexedDB !== "undefined") indexedDB.deleteDatabase(KEY_DB_NAME);
}

export async function linkDeviceWithInvite(code: string, passcode: string): Promise<{ token: string; authHandle: string }> {
  const res = await fetch("/api/auth/link-device", {
    method: "POST",
    headers: { "content-type": "application/json" },
    body: JSON.stringify({
      code,
      passcode,
      deviceLabel: "Web device",
    }),
  });

  if (!res.ok) {
    const data = await res.json().catch(() => null) as { error?: string } | null;
    throw new Error(data?.error ?? "Could not link this device with that invite");
  }

  return res.json() as Promise<{ token: string; authHandle: string }>;
}

class RequestFailure extends Error {
  constructor(readonly status: number, message: string) { super(message); }
}

async function jsonFetch<T>(url: string, body: unknown, token?: string): Promise<T> {
  const res = await fetch(url, {
    method: "POST",
    headers: { "content-type": "application/json", ...(token ? { Authorization: "Bearer " + token } : {}) },
    body: JSON.stringify(body),
  });
  const data = await res.json().catch(() => null) as T & { error?: string } | null;
  if (!res.ok) {
    throw new RequestFailure(res.status, data?.error ?? "Verification failed. Use a recent sign-in or your existing passcode.");
  }
  return data as T;
}

async function deriveLoginKey(phrase: string, salt: Uint8Array) {
  const { ml_dsa87 } = await import("@noble/post-quantum/ml-dsa.js");
  const encoder = new TextEncoder();
  const input = encoder.encode(phrase);
  try {
    const material = await crypto.subtle.importKey("raw", input, "PBKDF2", false, ["deriveBits"]);
    const seed = new Uint8Array(await crypto.subtle.deriveBits({
      name: "PBKDF2", salt: new Uint8Array(salt), iterations: 600000, hash: "SHA-256",
    }, material, 256));
    try {
      return ml_dsa87.keygen(seed);
    } finally { seed.fill(0); }
  } finally { input.fill(0); }
}

// A device-local salt and the user's phrase reconstruct a dedicated signing seed.
// Only a public verification key and a fresh proof of possession cross the wire.
export async function authenticateDevice(
  alias: string, phrase: string, bundle?: { kemPublicKey: string; dsaPublicKey: string },
): Promise<{ token: string; authHandle: string }> {
  const { ml_dsa87 } = await import("@noble/post-quantum/ml-dsa.js");
  const handle = await hashIdentityCode(alias);
  const action = bundle ? "register" : "login";
  const slot = "qs.auth.v1." + handle;
  const salt = bundle ? crypto.getRandomValues(new Uint8Array(32)) : base64ToBytes(localStorage.getItem(slot) ?? "");
  if (salt.length !== 32 || phrase.length < 16) throw new Error("Use your original browser, handle and device phrase.");
  const { secretKey, publicKey } = await deriveLoginKey(phrase, salt);
  try {
    const { challenge } = await jsonFetch<{challenge: string}>("/api/auth/pq/challenge", { handle });
    if (!/^[0-9a-f]{64}$/.test(challenge)) throw new Error("Invalid challenge");
    const message = JSON.stringify(["grp.chat/auth/v1", action, handle, challenge,
      ...(bundle ? [bundle.kemPublicKey, bundle.dsaPublicKey] : [])]);
    const signature = ml_dsa87.sign(new TextEncoder().encode(message), secretKey);
    const result = await jsonFetch<{token: string; authHandle: string}>("/api/auth/pq/" + action, {
      handle, challenge, publicKey: bytesToBase64(publicKey), signature: bytesToBase64(signature), ...bundle,
    });
    if (bundle) localStorage.setItem(slot, bytesToBase64(salt));
    return result;
  } finally { secretKey.fill(0); }
}

// Read only the durable, current bundle. Never repair, rotate, or replace keys
// during enrollment. A cached key alone may disappear on the next page load.
async function enrollmentKeys() {
  const values = await Promise.all([KEM_SK_KEY, KEM_PK_KEY, DSA_SK_KEY, DSA_PK_KEY].map(async key => {
    const saved = await getValueFromIndexedDb(key);
    const local = localStorage.getItem(key);
    if (!saved || (local && local !== saved)) {
      throw new Error("Use the original browser with its complete message keys. Keep your site data intact.");
    }
    return saved;
  }));
  return values.map(base64ToBytes);
}

export async function enrollDevice(alias: string, phrase: string, passcode?: string) {
  const handle = await hashIdentityCode(alias);
  const slot = "qs.auth.v1." + handle;
  if (!navigator.locks) throw new Error("This browser cannot safely save a new login.");
  return navigator.locks.request(slot, async () => {
    if (localStorage.getItem(slot) !== null) throw new Error("This browser already has login data. Try signing in with your device phrase.");
    if (phrase.length < 16 || phrase === passcode) throw new Error("Choose a separate device phrase of at least 16 characters.");
    const { ml_kem1024 } = await import("@noble/post-quantum/ml-kem.js");
    const { ml_dsa87 } = await import("@noble/post-quantum/ml-dsa.js");
    const [kemSk, kemPk, dsaSk, dsaPk] = await enrollmentKeys();
    const salt = crypto.getRandomValues(new Uint8Array(32));
    const encoded = bytesToBase64(salt);
    try {
      const { cipherText, sharedSecret } = ml_kem1024.encapsulate(kemPk);
      let opened: Uint8Array | undefined;
      try {
        opened = ml_kem1024.decapsulate(cipherText, kemSk);
        if (!sharedSecret.every((byte, i) => byte === opened![i])) throw new Error("Your message keys do not match. Use the original browser.");
      } finally { sharedSecret.fill(0); opened?.fill(0); }

      const token = passcode === undefined ? getToken() :
        (await jsonFetch<{ token: string }>("/api/auth/login", { handle, passcode })).token;
      if (!token) throw new Error("Use a recently signed-in device or your existing device passcode.");
      const { challenge } = await jsonFetch<{challenge: string}>("/api/auth/enrollment/challenge", { handle }, token);
      if (!/^[0-9a-f]{64}$/.test(challenge)) throw new Error("Invalid challenge");
      const login = await deriveLoginKey(phrase, salt);
      try {
        const publicKey = bytesToBase64(login.publicKey);
        const proof = new TextEncoder().encode(JSON.stringify(["grp.chat/enroll/v1", handle, challenge,
          publicKey, bytesToBase64(kemPk), bytesToBase64(dsaPk)]));
        const messageProof = ml_dsa87.sign(proof, dsaSk);
        if (!ml_dsa87.verify(messageProof, proof, dsaPk)) throw new Error("The signing keys on this device do not match.");
        const signature = ml_dsa87.sign(proof, login.secretKey);
        // Save before submission so a dropped success response cannot orphan a login.
        if (localStorage.getItem(slot) !== null) throw new Error("Login data changed. Try signing in.");
        localStorage.setItem(slot, encoded);
        if (localStorage.getItem(slot) !== encoded) throw new Error("Could not save device login data.");
        try {
          await jsonFetch("/api/auth/enrollment", {
            handle, challenge, publicKey, signature: bytesToBase64(signature), messageProof: bytesToBase64(messageProof),
          }, token);
        } catch (error) {
          // Only a definitive refusal allows removing our own unused salt.
          if (error instanceof RequestFailure && error.status === 401 && localStorage.getItem(slot) === encoded) {
            localStorage.removeItem(slot);
            throw error;
          }
          throw new Error("Enrollment could not be confirmed. Try the new phrase here and keep your site data intact.");
        }
      } finally { login.secretKey.fill(0); }
    } finally { kemSk.fill(0); dsaSk.fill(0); }
    // A successful insert alone is insufficient. Exercise the normal login path.
    return authenticateDevice(alias, phrase);
  });
}
