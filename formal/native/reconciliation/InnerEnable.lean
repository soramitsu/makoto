import InnerRows

/-! SVE access decisions before execution. When exception entry is
requested we expose the request and retain its post-state as an input.
An ordinary enable decision leaves the register projection unchanged. -/
namespace NiuePay.InnerEnable
open InnerEffects
set_option autoImplicit false

structure Input where
  el : BitVec 2
  sm : Bool
  sve : Bool
  sme : Bool
  vhe : Bool
  sel2 : Bool
  a32EL2 : Bool
  a32EL3 : Bool
  ns : Bool
  cpacr : BitVec 64
  cptr2 : BitVec 64
  cptr3 : BitVec 64
  hcr : BitVec 64
  edscr : BitVec 32
  scr : BitVec 64
  pc : BitVec 64
  condition : BitVec 5

inductive Cause where
  | sve | sme | notStreaming | fp | uncategorized
  deriving DecidableEq

inductive Action where
  | normal | undef | access (cause : Cause) (el : Nat)
  deriving DecidableEq

structure Request where
  cause : Cause
  target : Nat
  preferred : BitVec 64
  syndrome : Nat
  offset : Nat

def request (c : Bool) (x : Input) (cause : Cause) (el : Nat) : Request :=
  let iss := match cause with
    | .fp => if c then x.condition.toNat <<< 20 else x.condition.toNat * 2^20
    | .notStreaming => 2
    | _ => 0
  ⟨cause,el,x.pc,iss,0⟩

theorem request_eq (x : Input) (cause : Cause) (el : Nat) :
    request true x cause el = request false x cause el := by
  cases cause <;> simp [request,Nat.shiftLeft_eq]

theorem request_width (x : Input) (cause : Cause) (el : Nat) :
    (request true x cause el).syndrome < 2^25 := by
  have h := x.condition.isLt
  cases cause <;> simp [request,Nat.shiftLeft_eq] <;> omega

inductive Fault (ε : Type) where
  | undefined
  | architectural (e : ε)

abbrev Transfer (ε : Type) := Request → State → ε × State

def check {ε : Type} (c : Bool) (x : Input) (entry : Transfer ε) (state : State) :
    Action → Outcome (Fault ε)
  | .normal => .done state
  | .undef => .trapped .undefined state
  | .access cause el =>
    let r := entry (request c x cause el) state
    .trapped (.architectural r.1) r.2

theorem shared {ε : Type} (x : Input) (entry : Transfer ε) (state : State)
    (a : Action) : check true x entry state a = check false x entry state a := by
  cases a <;> simp [check,request_eq]

theorem normal_iff {ε : Type} (x : Input) (entry : Transfer ε) (state after : State)
    (a : Action) (c : Bool) :
    check c x entry state a = .done after ↔ a = .normal ∧ state = after := by
  cases a <;> simp [check]

#print axioms request_eq
#print axioms request_width
#print axioms shared
#print axioms normal_iff
end NiuePay.InnerEnable
