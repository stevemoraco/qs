# QuantumShield

QuantumShield is an experimental encrypted chat client for [grp.chat](https://grp.chat/). This branch is undergoing a rebuild. Do not use it for sensitive messages.

## Privacy Stack

QuantumShield is an experiment in truly ephemeral digital communication: content should be encrypted before transit, guarded during display, intentionally revealed only for the moment it is needed, and allowed to decay into useless ciphertext over time.

The privacy features this project combines:

| Icon | Feature | What it does |
| --- | --- | --- |
| Camera | Optional camera guard | On-device warning signals can miss captures and extra viewers. |
| Hold | One-at-a-time plaintext reveal | Messages stay encrypted in the UI until hover, tap, press, or hold reveal. Only one message is plaintext at a time, and it clears on release, blur, scroll, or background. |
| Mask | Codenamed people and rooms | Usernames, account names, and room names are hidden behind per-session codenames until hold-revealed. |
| Decay | Timed key expiry | TTL message keys are purged locally after expiry, and the API wipes expired wrapped key envelopes while retaining ciphertext. Without a usable key path, the message becomes unrecoverable noise. |
| Shield | Blur and tab awareness | Secure content is covered or blurred when the web app loses focus, the tab is hidden, printing starts, or the mobile app backgrounds. |
| Screen | Screenshot and print friction | The web client reacts to PrintScreen and print lifecycle events. Expo requests platform screen-capture prevention and warns on screenshot events where supported. |
| Key | Device-local identity keys | Post-quantum identity keys are generated locally during account creation. The v2 client can store an encrypted backup on the server. |
| Code | Rollable handles and invite codes | Users claim a globally unique handle and can mint invite codes with visibility scopes, use limits, allow lists, expirations, and roll/disable controls. |
| Login | Browser passkey | In v2, the local PRF unlocks a vault for a seven-primitive sign-in. |
| Session | Rotating device sessions | Each successful login issues a fresh bearer session, and logout deletes only that session. Handles can be disabled or rolled without reusing old names. |

## Start Here

- Use the live app: [grp.chat](https://grp.chat)
- Read this README on GitHub: [github.com/stevemoraco/qs#quantumshield](https://github.com/stevemoraco/qs#quantumshield)
- Install and use the app: [Using QuantumShield](https://github.com/stevemoraco/qs#using-quantumshield)
- Review privacy protections: [Privacy Behavior](https://github.com/stevemoraco/qs#privacy-behavior)
- Review release notes: [CHANGELOG.md](CHANGELOG.md)
- Run the project locally: [Development](https://github.com/stevemoraco/qs#development)
- Report vulnerabilities privately: [SECURITY.md](https://github.com/stevemoraco/qs/blob/main/SECURITY.md)
- Contribute patches: [CONTRIBUTING.md](https://github.com/stevemoraco/qs/blob/main/CONTRIBUTING.md)

## Using QuantumShield

QuantumShield has three supported surfaces:

- `Web app`: Open [grp.chat](https://grp.chat) in a modern browser and sign in or request clearance.
- `PWA`: Install [grp.chat](https://grp.chat) from Chrome, Edge, Safari, or a mobile browser so it launches from your home screen or app launcher.
- `Expo mobile app`: Run the native Expo client from this monorepo for device testing and mobile privacy controls.

All clients talk to the same API and use the same account system. Messages are encrypted client-side before they are sent. The server stores ciphertext, room metadata, push subscriptions, invite/alias code metadata, device-session records, and lead/account records, but not message plaintext.

Browser accounts and native device links use separate authentication paths.

- When [QS-AUTH-v2](lib/auth-v2/README.md) is enabled, enter your username and follow the passkey prompt. Your provider must support PRF.
- Keep your original browser and signed-in session until you have enrolled and verified another device. An existing account needs a recent session and its original message keys to enroll.
- The vault uses the enrollment handle. Changing a discovery alias does not migrate a vault.
- Use invite codes to link trusted devices or control who can discover and join you.

## PWA Install

Chrome or Edge on desktop:

1. Open [grp.chat](https://grp.chat).
2. Use the install icon in the address bar, or open the browser menu and choose `Install app`.
3. Launch QuantumShield from the installed app window.
4. Choose a username and follow the device prompt.

Chrome on Android:

1. Open [grp.chat](https://grp.chat).
2. Open the browser menu and choose `Install app` or `Add to Home screen`.
3. Open QuantumShield from the home screen.
4. Choose a username and follow the device prompt.

Safari on iPhone or iPad:

1. Open [grp.chat](https://grp.chat) in Safari.
2. Tap `Share`, then `Add to Home Screen`.
3. Open QuantumShield from the home screen.
4. Use the browser profile that registered the account.


## Expo Mobile App

The Expo app lives in `artifacts/mobile` and uses Expo Router. It is useful for native-device testing of chat, auth, screenshot controls, and app-background behavior.

Run it locally:

```sh
pnpm install
pnpm --filter @workspace/api-server run dev
pnpm --filter @workspace/mobile run dev
```

Then open the Expo development URL or QR code with Expo Go or a compatible development build. The mobile app expects the API server to be reachable through the Replit/Expo environment variables configured in `artifacts/mobile/package.json`.

Mobile behavior to know:

- Message plaintext is not shown by default. Press and hold `Encrypted - hold to reveal` to decrypt a message whose key exists on the device.
- Releasing the press hides plaintext again.
- Backgrounding the app clears any currently revealed plaintext.
- `expo-screen-capture` attempts to prevent screen capture for the chat screen where the platform supports it.
- If a screenshot event is reported, the app shows a warning banner.
- Existing platform credentials need a separate migration. Web Push has been retired.
- Alias and invite code behavior matches the web/PWA API: codes can be scoped, limited, expired, and rolled.

## Privacy Behavior

QuantumShield adds UI-level privacy controls on top of encryption. These controls reduce accidental exposure; they do not replace OS hardening, device security, or careful operational practice.

Web chat behavior:

- The chat surface is non-selectable and blocks the context menu.
- A global privacy shield covers the app when the window loses focus, the document is hidden, printing starts, or the `PrintScreen` key is detected.
- Individual room contents blur when the tab/window is hidden or blurred.
- Any revealed message plaintext is cleared on blur, tab hide, pointer release, pointer cancel, pointer leave, or message-list scroll.
- Messages use `Encrypted - hold to reveal`; plaintext is held in transient React state only while the interaction is active.
- Camera processing is opt-in. Detection is heuristic and limited by browser support.

Expo mobile behavior:

- The chat screen uses `expo-screen-capture` to request screenshot/screen-recording prevention where supported.
- Screenshot listener events trigger a visible warning banner.
- App background transitions clear any currently revealed plaintext.
- Messages use the same hold-to-reveal pattern as the web client.

These features are implemented primarily in `artifacts/web/src/pages/ChatApp.tsx`, `artifacts/web/src/index.css`, and `artifacts/mobile/app/app.tsx`.

Identity and access behavior:

- Registration creates an internal opaque account identifier and a required user-created handle stored as an alias code.
- Handles, aliases, and invite codes support visibility scopes, max-use limits, allow lists, expirations, active/inactive state, and roll timestamps.
- Search only returns active, public, non-expired identity codes.
- The new device login is experimental. Mobile and legacy device credentials need separate qualification.
- Session records are created on login and removed on logout.

## Status

This project is early-stage software. Treat cryptographic and security-sensitive changes as high risk: keep them small, reviewed, and covered by tests or documented manual verification.

## Stack

- pnpm workspaces, Node.js 24, TypeScript 5.9
- Web: React, Vite, Tailwind CSS, shadcn/ui, Wouter
- Mobile: Expo, React Native, Expo Router
- API: Express 5, PostgreSQL, Drizzle ORM
- API contract: OpenAPI in `lib/api-spec/openapi.yaml`, generated Zod schemas and React Query hooks
- Crypto dependencies: `@noble/post-quantum`, Web Crypto AES-GCM, argon2id

## Repository Layout

- `artifacts/web` - React web client
- `artifacts/mobile` - Expo mobile client
- `artifacts/api-server` - Express API server
- `lib/api-spec` - OpenAPI source of truth and code generation config
- `lib/api-zod` - generated/shared API validation schemas
- `lib/api-client-react` - generated/shared React Query client
- `lib/db` - Drizzle schema and database config
- `scripts` - repository maintenance scripts

## Requirements

- Node.js 24
- pnpm 10.26.1
- PostgreSQL for the API server

## Setup

```sh
pnpm install
```

Create local environment files as needed. Do not commit real secrets. At minimum, the API server expects:

```sh
DATABASE_URL=postgres://...
SESSION_SECRET=replace-me
```

## Development

```sh
pnpm --filter @workspace/api-server run dev
pnpm --filter @workspace/web run dev
pnpm --filter @workspace/mobile run dev
```

## Quality Gates

Run these before opening a pull request:

```sh
pnpm run typecheck
pnpm run build
pnpm audit --audit-level moderate
```

Regenerate API clients after changing the OpenAPI contract:

```sh
pnpm --filter @workspace/api-spec run codegen
```

Push database schema changes in development only:

```sh
ALLOW_DB_PUSH=1 pnpm --filter @workspace/db run push
```

For production or shared databases, do not use `drizzle-kit push` when it reports a data-risk prompt. Use the reviewed SQL scripts in `lib/db/migrations/manual/` instead.

## Security

Security reports should follow [SECURITY.md](SECURITY.md). The repo is configured with CI typechecks/builds, dependency review, Dependabot updates, CodeQL analysis, and a scheduled pnpm audit workflow.

## Contributing

See [CONTRIBUTING.md](CONTRIBUTING.md) for issue, pull request, review, and release guidance.

## License

MIT. See [LICENSE](LICENSE).
