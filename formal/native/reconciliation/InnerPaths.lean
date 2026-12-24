import InnerLengthRows

/-! Early exits in a decoder, in source order. A caller supplies state
observations at the actual reads and the five families of helper
transitions not expanded here. An exceptional result never resumes
the remainder of the decoder. -/
namespace NiuePay.InnerPaths
open ExecutionWrites
set_option autoImplicit false

inductive Fault where
  | error (kind argument span : String)
  | failed (span : String)
  deriving DecidableEq

inductive Action where
  | raise (why : Fault)
  | require (test : Expr) (span : String)
  | compatible (v : Expr)
  | helper (name : String) (site : Nat)

structure Event where
  active : Expr
  action : Action

structure Check where
  arm : Nat
  guard : Expr
  span : String

structure Code where
  early : List Event
  checks : List Check

structure Store (σ : Type) where
  compatible : Bool
  state : σ

variable {σ : Type}

/-- A response preserves any updates performed before a helper faults. -/
inductive Response (σ : Type) where
  | ok (s : Store σ)
  | thrown (s : Store σ) (f : Fault)

structure Pending (σ : Type) where
  s : Store σ
  exception : Option Fault

def encode : Response σ → Pending σ
  | .ok s => ⟨s, none⟩
  | .thrown s f => ⟨s, some f⟩

structure Machine (σ : Type) where
  lengths : InnerLengths.State
  read : Store σ → String → List Int → Int
  sail : String → Nat → Store σ → Response σ
  emitted : String → Nat → Store σ → Pending σ

def Implements (m : Machine σ) : Prop :=
  ∀ name site s, m.emitted name site s = encode (m.sail name site s)

def frame (m : Machine σ) (s : Store σ) : Frame :=
  let l := m.lengths
  ⟨l.word, l.passed, fun key args =>
    if key = "condition" then bit l.passed
    else if key = "state.zHaveSME" then bit l.sme
    else if key = "VL" then (InnerLengths.current l false false).2
    else m.read s key args⟩

def holds (m : Machine σ) (s : Store σ) (c : Bool) (q : Expr) : Bool :=
  test (eval (frame m s) c q)

theorem test_agreement (m : Machine σ) (s : Store σ) (q : Expr) :
    holds m s true q = holds m s false q := by
  simp [holds, expression]

def sourceAction (m : Machine σ) (s : Store σ) : Action → Response σ
  | .raise f => .thrown s f
  | .require q loc => if holds m s false q then .ok s else .thrown s (.failed loc)
  | .compatible v => .ok {s with compatible := holds m s false v}
  | .helper k i => m.sail k i s

def generatedAction (m : Machine σ) (s : Store σ) : Action → Pending σ
  | .raise f => ⟨s,some f⟩
  | .require q loc => ⟨s,if holds m s true q then none else some (.failed loc)⟩
  | .compatible v => ⟨{s with compatible := holds m s true v}, none⟩
  | .helper k i => m.emitted k i s

theorem effect (m : Machine σ) (same : Implements m) (s : Store σ) (a : Action) :
    generatedAction m s a = encode (sourceAction m s a) := by
  cases a with
  | require q loc => cases h : holds m s false q <;>
      simp [sourceAction, generatedAction, test_agreement, h, encode]
  | compatible v => simp [generatedAction,sourceAction,test_agreement,encode]
  | helper k i => exact same k i s
  | _ => rfl

def source (m : Machine σ) : List Event → Store σ → Response σ
  | [], s => .ok s
  | e::es, s =>
    if holds m s false e.active then
      match sourceAction m s e.action with
      | .ok next => source m es next
      | .thrown next f => .thrown next f
    else source m es s

def generated (m : Machine σ) : List Event → Pending σ → Pending σ
  | [], p => p
  | e::es, p =>
    if p.exception.isSome then p
    else if holds m p.s true e.active then generated m es (generatedAction m p.s e.action)
    else generated m es p

theorem stop (m : Machine σ) (es : List Event) (s : Store σ) (f : Fault) :
    generated m es ⟨s,some f⟩ = ⟨s,some f⟩ := by
  cases es <;> rfl

theorem early_paths (m : Machine σ) (same : Implements m) (es : List Event) (s : Store σ) :
    generated m es ⟨s,none⟩ = encode (source m es s) := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    cases h : holds m s false e.active
    · simpa [source,generated,test_agreement,h] using ih s
    · cases r : sourceAction m s e.action <;>
        simp [source, generated, test_agreement, h, effect m same, r, encode, stop, ih]

inductive Decision where
  | out (e : InnerLengths.Exit)
  | exception (e : Fault)
  deriving DecidableEq

def checkArm (m : Machine σ) (s : Store σ) (c : Bool) (checks : List Check)
    (out : InnerLengths.Exit) : Decision :=
  match out with
  | .call i =>
    match checks.find? (·.arm == i) with
    | none => .out out
    | some entry => if holds m s c entry.guard then .out out else .exception (.failed entry.span)
  | _ => .out out

theorem arm (m : Machine σ) (s : Store σ) (checks : List Check) (out : InnerLengths.Exit) :
    checkArm m s true checks out = checkArm m s false checks out := by
  cases out <;> simp [checkArm, test_agreement]

def follow (m : Machine σ) (code : Code) (c : Bool) (exit : InnerLengths.Exit)
    (s : Store σ) : Store σ × Decision :=
  let p := if c then generated m code.early ⟨s,none⟩ else encode (source m code.early s)
  match p.exception with
  | some f => (p.s, .exception f)
  | none => (p.s, checkArm m p.s c code.checks exit)

theorem same_path (m : Machine σ) (same : Implements m) (code : Code)
    (s : Store σ) (out : InnerLengths.Exit) :
    follow m code true out s = follow m code false out s := by
  simp [follow, early_paths m same, arm]

theorem selected (m : Machine σ) (same : Implements m) (code : Code)
    (s : Store σ) (d : InnerLengths.Certified) :
    follow m code true (InnerLengths.select m.lengths true d.row).2 s =
    follow m code false (InnerLengths.select m.lengths false d.row).2 s := by
  rw [(InnerLengths.terminal d m.lengths (fun _ => false)).1, same_path m same]

theorem at_call {m : Machine σ} {code : Code} {s next : Store σ}
    {out : InnerLengths.Exit} {i : Nat}
    (hit : follow m code false out s = (next,.out (.call i))) :
    source m code.early s = .ok next ∧ out = .call i := by
  cases h : source m code.early s with
  | thrown => simp [follow, h, encode] at hit
  | ok t =>
    cases out <;> simp [follow,h,encode,checkArm] at hit
    split at hit
    · simp_all
    · split at hit <;> simp_all

#print axioms test_agreement
#print axioms effect
#print axioms stop
#print axioms early_paths
#print axioms arm
#print axioms same_path
#print axioms selected
#print axioms at_call

end NiuePay.InnerPaths
