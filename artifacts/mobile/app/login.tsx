import { useEffect, useState, type ComponentProps } from "react";
import {
  View,
  Text,
  TouchableOpacity,
  StyleSheet,
  KeyboardAvoidingView,
  Platform,
  ScrollView,
  ActivityIndicator,
  Linking,
  TextInput,
} from "react-native";
import { useRouter } from "expo-router";
import { useSafeAreaInsets } from "react-native-safe-area-context";
import { Feather } from "@expo/vector-icons";
import * as LocalAuthentication from "expo-local-authentication";
import { sha256 } from "@noble/hashes/sha2.js";
import { bytesToHex } from "@noble/hashes/utils.js";
import { ml_kem1024 } from "@noble/post-quantum/ml-kem.js";
import { ml_dsa87 } from "@noble/post-quantum/ml-dsa.js";
import { useColors } from "@/hooks/useColors";
import { useAuth } from "@/context/AuthContext";
import { usePostAuthLogin } from "@workspace/api-client-react";

const GITHUB_URL = "https://github.com/stevemoraco/qs";

function normalizeCodeInput(value: string): string {
  return value.trim().replace(/^[@#]+/, "").toLowerCase();
}

function hashIdentityCode(value: string): string {
  const normalized = normalizeCodeInput(value);
  if (/^[a-f0-9]{64}$/.test(normalized)) return normalized;
  return bytesToHex(sha256(new TextEncoder().encode(`quantumshield-identity-v1:${normalized}`)));
}

function bytesToBase64(bytes: Uint8Array): string {
  let value = "";
  for (const byte of bytes) value += String.fromCharCode(byte);
  return btoa(value);
}

async function createAndUploadMessageKeyBundle(token: string, storeKeyPair: (kemSk: string, kemPk: string, dsaSk: string, dsaPk: string) => Promise<void>): Promise<void> {
  const kem = ml_kem1024.keygen();
  const dsa = ml_dsa87.keygen();
  const kemSignature = ml_dsa87.sign(kem.publicKey, dsa.secretKey);
  const kemPk = bytesToBase64(kem.publicKey);
  const dsaPk = bytesToBase64(dsa.publicKey);
  await storeKeyPair(bytesToBase64(kem.secretKey), kemPk, bytesToBase64(dsa.secretKey), dsaPk);
  const res = await fetch(Platform.OS === "web" ? "/api/keys/upload" : `https://${process.env.EXPO_PUBLIC_DOMAIN}/api/keys/upload`, {
    method: "POST",
    headers: {
      "content-type": "application/json",
      Authorization: `Bearer ${token}`,
    },
    body: JSON.stringify({
      kemPublicKey: kemPk,
      dsaPublicKey: dsaPk,
      kemSignature: bytesToBase64(kemSignature),
    }),
  });
  if (!res.ok) {
    const data = await res.json().catch(() => null) as { error?: string } | null;
    throw new Error(data?.error ?? "Could not publish this device message keys.");
  }
}

const PRIVACY_FEATURES: Array<{ icon: ComponentProps<typeof Feather>["name"]; label: string }> = [
  { icon: "camera", label: "Front-camera detection for nearby recording devices" },
  { icon: "mouse-pointer", label: "Messages decrypt only while held, one at a time" },
  { icon: "user-x", label: "Usernames and rooms stay codenamed until reveal" },
  { icon: "clock", label: "TTL keys and wrapped key envelopes expire into noise" },
  { icon: "eye-off", label: "Blur and background shields hide secure content" },
  { icon: "monitor", label: "Screenshot, screen-capture, and print friction" },
  { icon: "key", label: "Alias and invite codes scope discovery and access" },
  { icon: "lock", label: "Only the handle is typed; device verification unlocks local access" },
  { icon: "shield", label: "Fresh device sessions are issued and invalidated on logout" },
];

async function verifyDevice(promptMessage: string): Promise<void> {
  const hasHardware = await LocalAuthentication.hasHardwareAsync();
  const isEnrolled = await LocalAuthentication.isEnrolledAsync();
  if (!hasHardware || !isEnrolled) {
    throw new Error("Face ID or device biometrics are not set up.");
  }

  const result = await LocalAuthentication.authenticateAsync({
    promptMessage,
    fallbackLabel: "",
    disableDeviceFallback: true,
  });
  if (!result.success) {
    const reason = result.error ? ` (${result.error})` : "";
    throw new Error(`Face ID or biometric verification did not complete${reason}.`);
  }
}

export default function LoginScreen() {
  const colors = useColors();
  const insets = useSafeAreaInsets();
  const router = useRouter();
  const { getDevicePasscode, getLastHandle, setAuthHandle, setDevicePasscode, setLastHandle, setToken, storeKeyPair } = useAuth();

  const [handle, setHandle] = useState("");
  const [error, setError] = useState("");
  const [linkCode, setLinkCode] = useState("");
  const [isLinking, setIsLinking] = useState(false);

  const login = usePostAuthLogin({
    mutation: {
      onSuccess: async (data) => {
        await setToken(data.token);
        await setAuthHandle(data.authHandle);
        await setLastHandle(normalizeCodeInput(handle));
        router.replace("/app");
      },
      onError: () => {
        setError("This device is not linked for that handle. Link it with an invite from an active PWA session.");
      },
    },
  });

  useEffect(() => {
    getLastHandle().then((savedHandle) => {
      if (savedHandle) setHandle(savedHandle);
    });
  }, [getLastHandle]);

  const handleLogin = async () => {
    setError("");
    const normalizedHandle = normalizeCodeInput(handle);
    if (!normalizedHandle) {
      setError("Enter your handle once. This device will remember it after linking.");
      return;
    }
    const passcode = await getDevicePasscode();
    if (!passcode) {
      setError("No linked Expo device key found. Create an invite in the PWA, then link this device.");
      return;
    }
    try {
      await verifyDevice("Use linked Quantum Group Chat device");
    } catch (err: unknown) {
      setError(err instanceof Error ? err.message : "Device verification failed.");
      return;
    }
    login.mutate({ data: { handle: hashIdentityCode(normalizedHandle), passcode } });
  };

  const isLoading = login.isPending;
  const s = makeStyles(colors);

  const generateDevicePasscode = () => {
    const bytes = new Uint8Array(32);
    const getRandomValues = globalThis.crypto?.getRandomValues?.bind(globalThis.crypto);
    if (!getRandomValues) throw new Error("Secure random generator unavailable.");
    getRandomValues(bytes);
    return Array.from(bytes, (b) => b.toString(16).padStart(2, "0")).join("");
  };

  const handleLinkDevice = async () => {
    setError("");
    const code = normalizeCodeInput(linkCode);
    if (!code) {
      setError("Enter an invite code to link this device. Handles are for discovery only.");
      return;
    }
    try {
      setIsLinking(true);
      await verifyDevice("Link Quantum Group Chat device");
      const passcode = generateDevicePasscode();
      const url = Platform.OS === "web" ? "/api/auth/link-device" : `https://${process.env.EXPO_PUBLIC_DOMAIN}/api/auth/link-device`;
      const res = await fetch(url, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({ code, passcode, deviceLabel: Platform.OS }),
      });
      const data = await res.json();
      if (!res.ok) throw new Error(data?.error ?? "Could not link this device");
      await setToken(data.token);
      await setAuthHandle(data.authHandle);
      await setDevicePasscode(passcode);
      await createAndUploadMessageKeyBundle(data.token, storeKeyPair);
      setLinkCode("");
      const meUrl = Platform.OS === "web" ? "/api/auth/me" : `https://${process.env.EXPO_PUBLIC_DOMAIN}/api/auth/me`;
      const meRes = await fetch(meUrl, {
        headers: { Authorization: `Bearer ${data.token}` },
      });
      const me = await meRes.json().catch(() => null) as { primaryCode?: string | null; username?: string | null } | null;
      const savedHandle = normalizeCodeInput(me?.primaryCode ?? me?.username ?? "");
      if (savedHandle && savedHandle !== "sealed") await setLastHandle(savedHandle);
      router.replace("/app");
    } catch (err: unknown) {
      setError(err instanceof Error ? err.message : "Could not link this device with that invite.");
    } finally {
      setIsLinking(false);
    }
  };

  return (
    <KeyboardAvoidingView
      style={[s.root, { backgroundColor: colors.background }]}
      behavior={Platform.OS === "ios" ? "padding" : "height"}
    >
      <ScrollView
        contentContainerStyle={[s.scroll, { paddingTop: insets.top + 40, paddingBottom: insets.bottom + 24 }]}
        keyboardShouldPersistTaps="handled"
      >
        <View style={s.header}>
          <View style={[s.iconBox, { backgroundColor: colors.primary }]}>
            <Feather name="shield" size={20} color={colors.background} />
          </View>
          <Text style={[s.brand, { color: colors.foreground }]}>QUANTUM GROUP CHAT</Text>
        </View>

        <Text style={[s.title, { color: colors.foreground }]}>ACCESS TERMINAL</Text>
        <Text style={[s.subtitle, { color: colors.mutedForeground }]}>Use a linked Expo device key, or link this device with an invite from the PWA</Text>

        <View style={[s.card, { backgroundColor: colors.card, borderColor: colors.border }]}>
          <Text style={[s.label, { color: colors.mutedForeground }]}>HANDLE</Text>
          <TextInput
            style={[s.input, { backgroundColor: colors.background, borderColor: colors.border, color: colors.foreground }]}
            value={handle}
            onChangeText={setHandle}
            placeholder="@marlin"
            placeholderTextColor={colors.mutedForeground}
            autoCapitalize="none"
            autoComplete="username"
            testID="input-handle"
          />

          {!!error && (
            <View style={[s.errorBox, { backgroundColor: "#ef444420", borderColor: "#ef444440" }]}> 
              <Feather name="alert-circle" size={14} color={colors.destructive} />
              <Text style={[s.errorText, { color: colors.destructive }]}>{error}</Text>
            </View>
          )}

          <TouchableOpacity
            style={[s.btn, { backgroundColor: colors.primary }, isLoading && s.btnDisabled]}
            onPress={handleLogin}
            disabled={isLoading}
            testID="button-submit"
          >
            {isLoading ? (
              <ActivityIndicator color={colors.background} size="small" />
            ) : (
              <Text style={[s.btnText, { color: colors.background }]}>USE LINKED DEVICE</Text>
            )}
          </TouchableOpacity>
        </View>

        <TouchableOpacity onPress={() => router.push("/register")} style={s.link}>
          <Text style={[s.linkText, { color: colors.mutedForeground }]}>No account? <Text style={{ color: colors.primary }}>CREATE HANDLE</Text></Text>
        </TouchableOpacity>

        <View style={[s.card, { backgroundColor: colors.card, borderColor: colors.border }]}>
          <Text style={[s.ethosLabel, { color: colors.primary }]}>LINK THIS DEVICE</Text>
          <Text style={[s.securityText, { color: colors.mutedForeground, marginBottom: 12 }]}>Browser credentials stay bound to the browser origin. To use Expo Go, create a one-use invite in the PWA and link this device once.</Text>
          <TextInput
            style={[s.input, { backgroundColor: colors.background, borderColor: colors.border, color: colors.foreground }]}
            value={linkCode}
            onChangeText={setLinkCode}
            placeholder="invite code"
            placeholderTextColor={colors.mutedForeground}
            autoCapitalize="none"
            testID="input-link-code"
          />
          <TouchableOpacity
            style={[s.btn, { backgroundColor: colors.primary }, isLinking && s.btnDisabled]}
            onPress={handleLinkDevice}
            disabled={isLinking}
            testID="button-link-device"
          >
            {isLinking ? <ActivityIndicator color={colors.background} size="small" /> : <Text style={[s.btnText, { color: colors.background }]}>LINK WITH INVITE</Text>}
          </TouchableOpacity>
        </View>

        <View style={[s.securityNote, { borderColor: colors.border, backgroundColor: colors.card }]}> 
          <Feather name="lock" size={12} color={colors.primary} />
          <Text style={[s.securityText, { color: colors.mutedForeground }]}>Your private keys never leave this device</Text>
        </View>

        <View style={[s.ethosCard, { borderColor: `${colors.primary}40`, backgroundColor: colors.card }]}> 
          <Text style={[s.ethosLabel, { color: colors.primary }]}>ETHOS</Text>
          <Text style={[s.ethosText, { color: colors.mutedForeground }]}>What is the most secure ideal form of truly ephemeral digital communication? Quantum Group Chat is a working experiment to answer that with software communities can audit, improve, and rely on.</Text>
          <TouchableOpacity
            onPress={() => Linking.openURL(GITHUB_URL)}
            style={[s.githubBtn, { borderColor: colors.border }]}
            testID="button-github"
          >
            <Feather name="github" size={14} color={colors.primary} />
            <Text style={[s.githubText, { color: colors.foreground }]}>VIEW GITHUB</Text>
            <Feather name="external-link" size={12} color={colors.mutedForeground} />
          </TouchableOpacity>
        </View>

        <View style={[s.privacyCard, { borderColor: colors.border, backgroundColor: colors.card }]}> 
          <Text style={[s.ethosLabel, { color: colors.primary }]}>PRIVACY FEATURES</Text>
          {PRIVACY_FEATURES.map((feature) => (
            <View key={feature.label} style={s.featureRow}>
              <Feather name={feature.icon} size={14} color={colors.primary} />
              <Text style={[s.featureText, { color: colors.mutedForeground }]}>{feature.label}</Text>
            </View>
          ))}
        </View>
      </ScrollView>
    </KeyboardAvoidingView>
  );
}

const makeStyles = (colors: ReturnType<typeof useColors>) =>
  StyleSheet.create({
    root: { flex: 1 },
    scroll: { flexGrow: 1, paddingHorizontal: 24 },
    header: { flexDirection: "row", alignItems: "center", gap: 10, marginBottom: 40 },
    iconBox: { width: 32, height: 32, alignItems: "center", justifyContent: "center" },
    brand: { fontFamily: "Inter_700Bold", fontSize: 11, letterSpacing: 5 },
    title: { fontFamily: "Inter_700Bold", fontSize: 24, letterSpacing: -0.5, marginBottom: 8 },
    subtitle: { fontFamily: "Inter_400Regular", fontSize: 13, marginBottom: 28, lineHeight: 20 },
    card: { borderWidth: 1, padding: 20, marginBottom: 24 },
    label: { fontFamily: "Inter_500Medium", fontSize: 10, letterSpacing: 3, marginBottom: 8 },
    input: { borderWidth: 1, paddingHorizontal: 12, paddingVertical: 12, fontFamily: "Inter_400Regular", fontSize: 14 },
    errorBox: { flexDirection: "row", alignItems: "center", gap: 8, borderWidth: 1, padding: 10, marginTop: 12 },
    errorText: { fontFamily: "Inter_400Regular", fontSize: 12, flex: 1 },
    btn: { paddingVertical: 14, alignItems: "center", justifyContent: "center", marginTop: 20, flexDirection: "row", gap: 8 },
    btnDisabled: { opacity: 0.5 },
    btnText: { fontFamily: "Inter_700Bold", fontSize: 11, letterSpacing: 3 },
    link: { alignItems: "center", marginBottom: 20 },
    linkText: { fontFamily: "Inter_400Regular", fontSize: 13 },
    securityNote: { flexDirection: "row", alignItems: "center", gap: 8, borderWidth: 1, padding: 12 },
    securityText: { fontFamily: "Inter_400Regular", fontSize: 11, flex: 1 },
    ethosCard: { borderWidth: 1, padding: 16, marginTop: 14 },
    ethosLabel: { fontFamily: "Inter_700Bold", fontSize: 10, letterSpacing: 3, marginBottom: 8 },
    ethosText: { fontFamily: "Inter_400Regular", fontSize: 12, lineHeight: 19 },
    githubBtn: { marginTop: 14, borderWidth: 1, paddingVertical: 12, alignItems: "center", justifyContent: "center", flexDirection: "row", gap: 8 },
    githubText: { fontFamily: "Inter_700Bold", fontSize: 10, letterSpacing: 2.5 },
    privacyCard: { borderWidth: 1, padding: 16, marginTop: 14, gap: 12 },
    featureRow: { flexDirection: "row", alignItems: "flex-start", gap: 10 },
    featureText: { fontFamily: "Inter_400Regular", fontSize: 11, lineHeight: 17, flex: 1 },
  });
