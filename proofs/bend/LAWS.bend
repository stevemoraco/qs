import Base

type Item is Data:
  Cipher{}
  Blinded{}
  Private{}

def relay(x: Item) -> Bool:
  match x:
    case Cipher{}: True{}
    case Blinded{}: True{}
    case Private{}: False{}

# Private includes plaintext, keys, identities and raw media.
law private_blocked:
  {relay(Private{}) == False{} : Bool}

law service_possible:
  {Bool.and(relay(Cipher{}), relay(Blinded{})) == True{} : Bool}

type Algorithm is Data:
  PQ{}
  Approved384{}
  Forbidden256{}
  Unknown{}

def chain(xs: List<Algorithm>) -> Bool:
  match xs:
    case Nil{}: True{}
    case Con{h, t}:
      match h:
        case PQ{}: chain(t)
        case Approved384{}: chain(t)
        case Forbidden256{}: False{}
        case Unknown{}: False{}

law forbidden_anywhere:
  for prefix: List<Algorithm>
  for suffix: List<Algorithm>
  {chain(List.append(&1, Algorithm, prefix, Con{Forbidden256{}, suffix})) == False{} : Bool}

# Trusted verifier inputs: signature and nonce validity, time window and pin equality.
def admit(bound: Bool, fresh: Bool, pinned: Bool) -> Bool:
  Bool.and(bound, Bool.and(fresh, pinned))

law reject_stale:
  for b: Bool
  for p: Bool
  {admit(b, False{}, p) == False{} : Bool}

law reject_unpinned:
  for b: Bool
  for f: Bool
  {admit(b, f, False{}) == False{} : Bool}

law reject_unbound:
  for f: Bool
  for p: Bool
  {admit(False{}, f, p) == False{} : Bool}

law positive_attestation:
  {admit(True{}, True{}, True{}) == True{} : Bool}

type Display is Data:
  Screen{visible: Bool, cell: Nat}

type Stop is Data:
  Release{}
  Blur{}
  Background{}
  ExtraViewer{}
  Lens{}
  Capture{}
  GuardLost{}
  Expiry{}
  Revoke{}

type ActionQS is Data:
  Hold{valid: Bool, value: Nat}
  End{reason: Stop}

def step(s: Display, e: ActionQS) -> Display:
  match e:
    case Hold{valid, value}:
      match valid:
        case True{}: Screen{True{}, value}
        case False{}: Screen{False{}, 0n}
    case End{reason}: Screen{False{}, 0n}

law stop_wipes_each_cell:
  for s: Display
  for reason: Stop
  {step(s, End{reason}) == Screen{False{}, 0n} : Display}

law denied_wipes:
  for s: Display
  for x: Nat
  {step(s, Hold{False{}, x}) == Screen{False{}, 0n} : Display}

law reveal_possible:
  for s: Display
  for x: Nat
  {step(s, Hold{True{}, x}) == Screen{True{}, x} : Display}

# The verifier supplies fresh owner authorization and both signature checks.
type Archive is Type:
  Account{keys: Nat, messages: Nat, logins: List<Nat>}

def enroll(fresh: Bool, proofs: Bool, a: Archive, login: Nat) -> Archive:
  match fresh:
    case False{}: a
    case True{}:
      match proofs:
        case False{}: a
        case True{}:
          match a:
            case Account{k, m, old}: Account{k, m, Con{login, old}}

law no_session_no_change:
  for a: Archive
  for proofs: Bool
  for login: Nat
  {enroll(False{}, proofs, a, login) == a : Archive}

law no_proofs_no_change:
  for a: Archive
  for login: Nat
  {enroll(True{}, False{}, a, login) == a : Archive}

law login_only:
  for k: Nat
  for m: Nat
  for old: List<Nat>
  for login: Nat
  {enroll(True{}, True{}, Account{k,m,old}, login) == Account{k,m,Con{login,old}} : Archive}

# Inputs in order: SHAKE, SHA2, ML-DSA, McEliece, salted Frodo, HQC-5,
# ML-KEM, pinned origin and mutual Finished. The verifier supplies the bits.
def auth_v2(spent: Bool, curve256: Bool, a: Bool, b: Bool, c: Bool, d: Bool, e: Bool, f: Bool, g: Bool, pin: Bool, mac: Bool) -> Bool:
  match spent:
    case True{}: False{}
    case False{}:
      match curve256:
        case True{}: False{}
        case False{}:
          Bool.and(a, Bool.and(b, Bool.and(c, Bool.and(d, Bool.and(e, Bool.and(f, Bool.and(g, Bool.and(pin, mac))))))))

law v2_positive:
  {auth_v2(False{},False{},True{},True{},True{},True{},True{},True{},True{},True{},True{}) == True{} : Bool}

law v2_replay:
  for x: Bool
  {auth_v2(True{},x,True{},True{},True{},True{},True{},True{},True{},True{},True{}) == False{} : Bool}

law v2_forbidden:
  {auth_v2(False{},True{},True{},True{},True{},True{},True{},True{},True{},True{},True{}) == False{} : Bool}

law v2_shake:
  {auth_v2(False{},False{},False{},True{},True{},True{},True{},True{},True{},True{},True{}) == False{} : Bool}

law v2_sha2:
  {auth_v2(False{},False{},True{},False{},True{},True{},True{},True{},True{},True{},True{}) == False{} : Bool}

law v2_mldsa:
  {auth_v2(False{},False{},True{},True{},False{},True{},True{},True{},True{},True{},True{}) == False{} : Bool}

law v2_mc:
  {auth_v2(False{},False{},True{},True{},True{},False{},True{},True{},True{},True{},True{}) == False{} : Bool}

law v2_frodo:
  {auth_v2(False{},False{},True{},True{},True{},True{},False{},True{},True{},True{},True{}) == False{} : Bool}

law v2_hqc:
  {auth_v2(False{},False{},True{},True{},True{},True{},True{},False{},True{},True{},True{}) == False{} : Bool}

law v2_mlkem:
  {auth_v2(False{},False{},True{},True{},True{},True{},True{},True{},False{},True{},True{}) == False{} : Bool}

law v2_origin:
  {auth_v2(False{},False{},True{},True{},True{},True{},True{},True{},True{},False{},True{}) == False{} : Bool}

law v2_finished:
  {auth_v2(False{},False{},True{},True{},True{},True{},True{},True{},True{},True{},False{}) == False{} : Bool}
