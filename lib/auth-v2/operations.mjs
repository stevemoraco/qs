import {
  begin,
  finish,
  validateEnrollment,
  verify,
  revokeMessage,
} from "./protocol.mjs";
import { split } from "./core.mjs";
export function operations(pq, service) {
  return async (op, ...args) => {
    switch (op) {
      case "begin":
        return begin(pq, service, ...args);
      case "finish":
        try {
          return await finish(pq, service, ...args);
        } finally {
          args[2].fill(0);
        }
      case "validate":
        return validateEnrollment(pq, ...args);
      case "revoke": {
        const [root, id, device, sig] = args;
        return verify(
          pq,
          split(root, [64, 64, 2592]),
          revokeMessage(id, device),
          sig,
        );
      }
      default:
        throw Error();
    }
  };
}
