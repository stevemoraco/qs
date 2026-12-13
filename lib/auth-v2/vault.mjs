import { secretSizes, publicSize, signatureSize } from "./protocol.mjs";
export const messageSizes = [3168, 1568, 4896, 2592];
export const vaultFields = [
  36,
  32,
  8,
  2720,
  ...secretSizes.slice(0, 3),
  ...secretSizes,
  ...messageSizes,
];
export const sealedSize = 28 + vaultFields.reduce((a, b) => a + b, 0);
export const enrollmentSizes = [
  64,
  32,
  36 + 32 + publicSize + 2720 + 2 * signatureSize,
  1568,
  2592,
  sealedSize,
];
