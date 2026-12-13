import { Switch, Route, Router as WouterRouter, Redirect } from "wouter";
import { QueryClient, QueryClientProvider } from "@tanstack/react-query";
import { Toaster } from "@/components/ui/toaster";
import { TooltipProvider } from "@/components/ui/tooltip";
import { getDsaPublicKey, getKemPublicKey, isAuthenticated, vaultReloaded } from "@/lib/auth";
import Landing from "@/pages/Landing";
import Subscription from "@/pages/Subscription";
import Enroll from "@/pages/Enroll";
import Login, { LegacyLogin } from "@/pages/Login";
import Register from "@/pages/Register";
import ChatApp from "@/pages/ChatApp";
import NotFound from "@/pages/not-found";


const queryClient = new QueryClient({
  defaultOptions: {
    queries: {
      retry: 1,
      staleTime: 30_000,
    },
  },
});

function ProtectedRoute({ component: Component }: { component: React.ComponentType }) {
  if (vaultReloaded()) return <Redirect to="/login" />;
  const offlineVaultAvailable =
    typeof navigator !== "undefined" &&
    !!getKemPublicKey() &&
    !!getDsaPublicKey();
  if (!isAuthenticated() && !offlineVaultAvailable) return <Redirect to="/login" />;
  return <Component />;
}

function Router() {
  return (
    <Switch>
      <Route path="/" component={Landing} />
      <Route path="/checkout">{() => <Subscription />}</Route>
      <Route path="/terms">{() => <Subscription terms />}</Route>
      <Route path="/enroll" component={Enroll} />
      <Route path="/login/legacy" component={LegacyLogin} />
      <Route path="/login" component={Login} />
      <Route path="/register" component={Register} />
      <Route path="/app">
        {() => <ProtectedRoute component={ChatApp} />}
      </Route>
      <Route component={NotFound} />
    </Switch>
  );
}

function App() {
  return (
    <QueryClientProvider client={queryClient}>
      <TooltipProvider>
        <WouterRouter base={import.meta.env.BASE_URL.replace(/\/$/, "")}>
          <Router />
        </WouterRouter>
        <Toaster />
      </TooltipProvider>
    </QueryClientProvider>
  );
}

export default App;
