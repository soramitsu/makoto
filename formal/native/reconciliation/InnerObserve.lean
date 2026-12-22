import InnerPaths
import FeatureBank

/-! Instantiate decoder reads with the same reset parameters used to
initialize the feature bank. Undefined constraints take the specific
choice made by this C build. -/
namespace NiuePay.InnerObserve
open InnerPaths ExecutionWrites FeatureBank
set_option autoImplicit false
set_option maxRecDepth 16384

structure Boot where
  initial : Bank
  implementation : Bank
  clear : Bool

def query (b : Boot) (c : Bool) (f : Feature) : Bool :=
  if c then
    ((program b.initial b.implementation b.clear).bind (fun a => get a f)).getD false
  else sail b.initial b.implementation b.clear f.val

theorem query_eq (b : Boot) (f : Feature) : query b true f = query b false f := by
  simp [query, FeatureBank.initialized, FeatureBank.lookup]

structure Table where
  names : List (String × Feature)
  constants : List (String × Int)
  fields : List (String × String × Nat)
  sme : Feature

/-- Each register supplied by the caller has its 64-bit representation
in the reply bank. One-bit field extraction reuses the slice proof. -/
def field (c : Bool) (value : Int) (n : Nat) : Int :=
  eval ⟨0,false,fun _ _ => 0⟩ c (.slice n 1 (by decide) (.num value))

theorem field_eq (v : Int) (n : Nat) : field true v n = field false v n := expression _ _

variable {σ : Type}

def observe (m : Machine σ) (t : Table) (b : Boot) (c : Bool) (s : Store σ)
    (key : String) (args : List Int) : Int :=
  match t.names.lookup key with
  | some f => bit (query b c f)
  | none =>
    match t.constants.lookup key with
    | some v => v
    | none =>
      match t.fields.lookup key with
      | some (reg,n) => field c (m.read s reg []) n
      | none =>
        if key = "feature" then
          let i := (args.headD 0).toNat
          if h : i < 258 then bit (query b c ⟨i,h⟩) else 0
        else m.read s key args

theorem observations (m : Machine σ) (t : Table) (b : Boot) :
    observe m t b true = observe m t b false := by
  funext s k a
  simp [observe,query_eq,field_eq]

def configure (m : Machine σ) (t : Table) (b : Boot) (c : Bool) : Machine σ :=
  {m with read := observe m t b c, lengths := {m.lengths with sme := query b c t.sme}}

theorem configured (m : Machine σ) (t : Table) (b : Boot) :
    configure m t b true = configure m t b false := by
  simp [configure,observations,query_eq]

/-- This helper consists solely of conditional throws. Its contract
requires no agreement about the result of any other helper transfer. -/
def pure (events : List Event) : Prop :=
  ∀ e ∈ events, ∃ f, e.action = .raise f

theorem throws (m : Machine σ) (es : List Event) (ok : pure es) (s : Store σ) :
    generated m es ⟨s,none⟩ = encode (source m es s) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨f,h⟩ := ok e (by simp)
    have rest : pure es := fun a ha => ok a (by simp [ha])
    cases g : holds m s false e.active <;>
      simp [source, generated,test_agreement, g,h,generatedAction,sourceAction,stop,encode,ih rest]

def install (m : Machine σ) (es : List Event) : Machine σ :=
  {m with
    sail := fun k i s =>
      if k = "CheckMOPSEnabled" then source m es s else m.sail k i s
    emitted := fun k i s =>
      if k = "CheckMOPSEnabled" then generated m es ⟨s,none⟩ else m.emitted k i s}

def Others (m : Machine σ) : Prop :=
  ∀ k, k ≠ "CheckMOPSEnabled" → ∀ i s, m.emitted k i s = encode (m.sail k i s)

theorem checks (m : Machine σ) (es : List Event) (ok : pure es) (others : Others m) :
    Implements (install m es) := by
  intro name i s
  by_cases h : name = "CheckMOPSEnabled"
  · simp [install,h,throws m es ok]
  · simp [install,h,others name h]

theorem decoder (m : Machine σ) (t : Table) (b : Boot)
    (es : List Event) (ok : pure es) (others : Others m)
    (code : Code) (s : Store σ) (out : InnerLengths.Exit) :
    follow (install (configure m t b true) es) code true out s =
    follow (install (configure m t b false) es) code false out s := by
  rw [configured]
  exact same_path _ (checks (configure m t b false) es ok others) _ _ _

#print axioms query_eq
#print axioms field_eq
#print axioms observations
#print axioms configured
#print axioms throws
#print axioms checks
#print axioms decoder
end NiuePay.InnerObserve
