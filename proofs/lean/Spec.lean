namespace Shield

-- Opaque labels stand for artifacts produced outside this model.
inductive Item where
  | ciphertext | blinded | message | media | prompt | secretKey | member
  deriving DecidableEq

def outbound : Item → Bool
  | .ciphertext | .blinded => true
  | _ => false

def observe (xs : List Item) := xs.filter outbound

theorem operator_view (xs : List Item) (x : Item) (h : x ∈ observe xs) :
    x = .ciphertext ∨ x = .blinded := by
  have ok := (List.mem_filter.mp h).2
  cases x <;> simp_all [outbound]

theorem no_key (xs : List Item) : .secretKey ∉ observe xs := by
  simp [observe, outbound]

inductive Algorithm where
  | mlKem1024 | mlDsa87 | p384 | p256 | unknown
  deriving DecidableEq

def allowed : Algorithm → Bool
  | .mlKem1024 | .mlDsa87 | .p384 => true
  | _ => false

theorem no_forbidden_curve (chain : List Algorithm) (ok : chain.all allowed = true) :
    .p256 ∉ chain ∧ .unknown ∉ chain := by
  simp only [List.all_eq_true] at ok
  exact ⟨fun h => by simpa [allowed] using ok .p256 h,
         fun h => by simpa [allowed] using ok .unknown h⟩

structure Evidence where
  signed : Bool
  unused : Bool
  nonce : Nat
  issued : Nat
  measurement : Nat
  chain : List Algorithm

def qualifies (q : Evidence) (nonce now maxAge pin : Nat) : Prop :=
  q.signed = true ∧ q.unused = true ∧ q.nonce = nonce ∧
  q.issued ≤ now ∧ now < q.issued + maxAge ∧ q.measurement = pin ∧
  q.chain = [.p384, .p384, .mlKem1024]

theorem fresh_pinned {q : Evidence} {nonce now age pin : Nat}
    (ok : qualifies q nonce now age pin) :
    q.unused = true ∧ q.nonce = nonce ∧ q.issued ≤ now ∧ now - q.issued < age ∧
    q.measurement = pin ∧ .p256 ∉ q.chain := by
  obtain ⟨_, unused, bound, past, fresh, pinned, chain⟩ := ok
  exact ⟨unused, bound, past, by omega, pinned, by simp [chain]⟩

structure Display where
  visible : Bool
  ram : List Nat
  deriving DecidableEq

inductive Event where
  | hold (authorized : Bool) (bytes : List Nat)
  | release | blur | background | extraViewer | lens | capture | guardLost | revoke | expire
  deriving DecidableEq

def wipe (s : Display) : Display := ⟨false, s.ram.map (fun _ => 0)⟩

def step (s : Display) : Event → Display
  | .hold true bytes => ⟨true, bytes⟩
  | _ => wipe s

theorem immediate_cover (s : Display) (e : Event)
    (h : ∀ b, e ≠ .hold true b) :
    (step s e).visible = false ∧ (∀ x ∈ (step s e).ram, x = 0) := by
  have clear : step s e = wipe s := by
    cases e with
    | hold a b => cases a <;> simp_all [step]
    | _ => rfl
  simp [clear, wipe]

theorem release_after_trace (s : Display) (events : List Event) :
    (step (events.foldl step s) .release).visible = false ∧
    ∀ x ∈ (step (events.foldl step s) .release).ram, x = 0 :=
  immediate_cover _ _ (by simp)

example : observe [.prompt, .blinded, .secretKey, .ciphertext] = [.blinded, .ciphertext] := rfl
example : qualifies ⟨true,true,7,90,42,[.p384,.p384,.mlKem1024]⟩ 7 93 4 42 := by
  simp [qualifies]
example : (step ⟨false, []⟩ (.hold true [9])).visible = true := rfl

#print axioms operator_view
#print axioms no_key
#print axioms no_forbidden_curve
#print axioms fresh_pinned
#print axioms immediate_cover
#print axioms release_after_trace
-- Abstract verifier results. Login credentials are separate from message keys.
structure Account where
  keys : List Nat
  messages : List Nat
  logins : List Nat

def enroll (a : Account) (fresh proofs : Bool) (login : Nat) : Account :=
  if fresh && proofs then { a with logins := login :: a.logins } else a

theorem enrollment_denied (a : Account) (fresh proofs : Bool) (login : Nat)
    (h : fresh = false ∨ proofs = false) : enroll a fresh proofs login = a := by
  rcases h with h | h <;> simp [enroll, h]

theorem enrollment_preserves (a : Account) (fresh proofs : Bool) (login : Nat) :
    (enroll a fresh proofs login).keys = a.keys ∧
    (enroll a fresh proofs login).messages = a.messages ∧
    ∀ c ∈ a.logins, c ∈ (enroll a fresh proofs login).logins := by
  unfold enroll
  split <;> simp <;> intro c h <;> exact Or.inr h

#print axioms enrollment_denied
#print axioms enrollment_preserves
end Shield

namespace Shield.AuthV2

-- Abstract verifier outputs. No assumption about computational independence.
structure Evidence where
  shake : Bool
  sha2 : Bool
  mlDsa : Bool
  mc : Bool
  frodo : Bool
  hqc : Bool
  mlKem : Bool
  pinned : Bool
  finished : Bool
  p256 : Bool

def accept (e : Evidence) (spent : Bool) : Bool :=
  e.shake && e.sha2 && e.mlDsa && e.mc && e.frodo && e.hqc && e.mlKem &&
  e.pinned && e.finished && !e.p256 && !spent

theorem mandatory (e : Evidence) (spent : Bool) (h : accept e spent = true) :
    e.shake ∧ e.sha2 ∧ e.mlDsa ∧ e.mc ∧ e.frodo ∧ e.hqc ∧ e.mlKem ∧
    e.pinned ∧ e.finished ∧ e.p256 = false ∧ spent = false := by
  simpa [accept, and_assoc] using h

def consume (e : Evidence) (spent : Bool) := spent || accept e spent

theorem no_replay (first next : Evidence) (spent : Bool)
    (h : accept first spent = true) : accept next (consume first spent) = false := by
  simp [consume, h]
  simp [accept]

-- Ordered fixed-width inputs to the KDF, before hashing.
abbrev Inputs := Fin 208 → UInt8
def bind (mc : Inputs) (f : Fin 21696 → UInt8) (h : Fin 14421 → UInt8)
    (m : Fin 1568 → UInt8) := (mc,f,h,m)

theorem binding (a b : Inputs) (f g h i m n)
    (eq : bind a f h m = bind b g i n) : a = b ∧ f = g ∧ h = i ∧ m = n := by
  simpa [bind] using eq

example : accept ⟨true,true,true,true,true,true,true,true,true,false⟩ false = true := rfl
#print axioms mandatory
#print axioms no_replay
#print axioms binding
end Shield.AuthV2
