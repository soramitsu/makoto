import ClosureVectorUnpack
import ConcreteVectorDecode

/-! A64 FPProcessException up to the call to AArch64_TakeException. -/
namespace NiuePay.ClosureVectorEffects
open NiuePay.ClosureVectorUnpack
set_option autoImplicit false
set_option maxHeartbeats 2000000

inductive Event where
  | invalid | inexact | denorm
  deriving DecidableEq, Repr

def index : Event → Nat
  | .invalid => 0
  | .inexact => 4
  | .denorm => 7

structure Settings where
  fpcr : BitVec 64
  alt : Bool
  sme : Bool
  streaming : Bool
  fullA64 : Bool
  el : BitVec 2
  el2Enabled : Bool
  tge : Bool
  pc : BitVec 64

/-- This records only the fields consumed at the trap interface. Unknown
    physical addresses and other inert exception fields are outside the projection. -/
structure Trap where
  el : BitVec 2
  syndrome : BitVec 25
  preferred : BitVec 64
  offset : Nat
  deriving DecidableEq

structure Choices where
  accumulated : BitVec 8
  ase : Bool
  unknown3 : BitVec 3

def selected : Choices := ⟨0,false,0⟩

def enabled (cfg : Settings) (e : Event) : Bool :=
  cfg.fpcr.getLsbD (index e + 8) &&
    ((!cfg.sme || !cfg.streaming) || cfg.fullA64)

def cEnabled (cfg : Settings) (e : Event) : Bool :=
  if (cfg.fpcr >>> (index e + 8)).getLsbD 0 then
    if cfg.sme then (if cfg.streaming then cfg.fullA64 else true) else true
  else false

theorem enable (c : Settings) (e : Event) : cEnabled c e = enabled c e := by
  simp only [cEnabled,enabled,BitVec.getLsbD_ushiftRight,Nat.add_zero]
  cases c.sme <;> cases c.streaming <;> cases c.fullA64 <;> simp

/-- The pinned implementation sets TFV even for an ASE instruction. -/
def syndrome (ase : Bool) (acc : BitVec 8) (unknown3 : BitVec 3) : BitVec 25 :=
  let tfv : BitVec 25 := if ase then (if true then 1 else 0) else 1
  (tfv <<< 23) ||| ((unknown3.setWidth 25) <<< 8) |||
    ((acc.extractLsb' 7 1).setWidth 25 <<< 7) ||| (acc.extractLsb' 0 5).setWidth 25

def sourceTrap (cfg : Settings) (choice : Choices) (e : Event) : Trap :=
  let acc := choice.accumulated ||| (1#8 <<< index e)
  let target := if cfg.el.toNat > 1 then cfg.el
                else if cfg.el2Enabled && cfg.tge then 2 else 1
  ⟨target,syndrome choice.ase acc choice.unknown3,cfg.pc,0⟩

def cTrap (cfg : Settings) (e : Event) : Trap :=
  let route := if cfg.el2Enabled then cfg.tge else false
  let target := if cfg.el.toNat > 1 then cfg.el else if route then 2 else 1
  let updated := 0#8 ||| (1#8 <<< index e)
  let high := (updated >>> 7) &&& 1#8
  let low := updated &&& 31#8
  let field := (1#25 <<< 23) ||| (high.setWidth 25 <<< 7) ||| low.setWidth 25
  ⟨target,field,cfg.pc,0⟩

theorem trap (cfg : Settings) (e : Event) : cTrap cfg e = sourceTrap cfg selected e := by
  have routing : (if cfg.el2Enabled then cfg.tge else false) = (cfg.el2Enabled && cfg.tge) := by
    cases cfg.el2Enabled <;> rfl
  simp only [cTrap,sourceTrap,routing,selected]
  cases e <;> rfl

theorem syndromes (cfg : Settings) :
    (cTrap cfg .invalid).syndrome = 0x800001 ∧
    (cTrap cfg .inexact).syndrome = 0x800010 ∧
    (cTrap cfg .denorm).syndrome = 0x800080 := by
  exact ⟨rfl,rfl,rfl⟩

structure State (σ : Type) where
  fpsr : BitVec 64
  rest : σ

variable {σ : Type}

/-- True indicates the generated have_exception exit. A delivery routine
    can update the rest of the architecture whether or not it exits. -/
abbrev Deliver (σ : Type) := Trap → State σ → State σ × Bool
abbrev Step (σ : Type) := Event → State σ → State σ × Bool

def setFlag (e : Event) (s : State σ) : State σ :=
  {s with fpsr := s.fpsr ||| (1#64 <<< index e)}

theorem flag (s : State σ) (e : Event) (i : Nat) (fit : i < 64) :
    (setFlag e s).fpsr.getLsbD i = (s.fpsr.getLsbD i || decide (i = index e)) := by
  simp only [setFlag,BitVec.getLsbD_or,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_one]
  by_cases lt : i < index e
  · simp [lt,Nat.ne_of_lt lt]
  · by_cases eq : i = index e
    · subst i
      simp [fit]
    · simp [eq,lt,show i-index e ≠ 0 by omega]

def sourceStep (cfg : Settings) (choice : Choices) (take : Deliver σ) : Step σ :=
  fun e s => if enabled cfg e then take (sourceTrap cfg choice e) s else (setFlag e s,false)

def cStep (cfg : Settings) (take : Deliver σ) : Step σ :=
  fun e s => if cEnabled cfg e then take (cTrap cfg e) s else
    ({s with fpsr := s.fpsr ||| (1#64 <<< index e)},false)

theorem process (cfg : Settings) (take : Deliver σ) :
    cStep cfg take = sourceStep cfg selected take := by
  funext e s
  simp only [cStep,sourceStep,enable,trap,setFlag]

def run (step : Step σ) : List Event → State σ → State σ × Bool
  | [],s => (s,false)
  | e::es,s =>
    let (next,exception) := step e s
    if exception then (next,true) else run step es next

theorem stopped (step : Step σ) (e : Event) (es : List Event) (s t : State σ)
    (fault : step e s = (t,true)) : run step (e::es) s = (t,true) := by
  simp [run,fault]

def noTrap (cfg : Settings) : Prop := ∀ e, enabled cfg e = false

theorem disabled (cfg : Settings) (h : noTrap cfg) (choice : Choices)
    (take : Deliver σ) : cStep cfg take = sourceStep cfg choice take := by
  funext e s
  simp [cStep,sourceStep,enable,h e,setFlag]

def flags : List Event → BitVec 64
  | [] => 0
  | e::es => (1#64 <<< index e) ||| flags es

theorem accumulates (cfg : Settings) (h : noTrap cfg) (take : Deliver σ)
    (events : List Event) (s : State σ) :
    run (cStep cfg take) events s = ({s with fpsr := s.fpsr ||| flags events}, false) := by
  induction events generalizing s with
  | nil => simp [run,flags]
  | cons e es ih =>
    rw [run]
    simp only [cStep,enable,h e,Bool.false_eq_true,if_false]
    exact (ih {s with fpsr := s.fpsr ||| (1#64 <<< index e)}).trans
      (by simp [flags,BitVec.or_assoc])

#print axioms enable
#print axioms trap
#print axioms syndromes
#print axioms flag
#print axioms process
#print axioms stopped
#print axioms disabled
#print axioms accumulates
end NiuePay.ClosureVectorEffects
