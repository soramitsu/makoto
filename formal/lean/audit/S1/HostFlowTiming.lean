import HostFlowLocal

/-! Count one tick per fetched statement. A terminal conditional
    enters one child and never resumes the exhausted parent block. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence
open Schema Raw Full Goal
set_option autoImplicit false
set_option maxHeartbeats 4000000

def chain (p : Schema.Program) : Block → Bool
  | [⟨.Return _,_,_⟩] => true
  | [⟨.If c yes no,_,_⟩] => stays c && chain p yes && chain p no
  | ⟨.Call (some d) (.Fn j) xs [],_,_⟩::rest =>
    Machine.marked p (.Call (some d) (.Fn j) xs []) && chain p rest
  | ⟨k,_,_⟩::rest => localOp k && chain p rest
  | [] => false

def ticks (join : Nat → Nat → Nat) : Block → Nat
  | [] => 0
  | ⟨.If _ yes no,_,_⟩::_ => join (ticks join yes) (ticks join no) + 1
  | _::rest => ticks join rest + 1

def Timing (low high n : Nat) (code : Block) :=
  low ≤ n + ticks min code ∧ n + ticks max code ≤ high

variable {low high n : Nat} {site : Nat} {sp : Schema.Span} {xs : Block}

theorem smaller {p : Schema.Program} (ok : chain p xs = true)
    (bound : Timing low high n xs) : n < high := by
  have upper := bound.2
  cases xs with
  | nil => simp [chain] at ok
  | cons stmt rest =>
    obtain ⟨k,site,sp⟩ := stmt
    cases k <;> simp only [ticks] at upper <;> omega

theorem ordinaryTime {k : StmtKind} (kind : localOp k = true)
    (bound : Timing low high n (⟨k,site,sp⟩::xs)) :
    Timing low high (n+1) xs := by
  have one (join : Nat → Nat → Nat) :
      ticks join (⟨k,site,sp⟩::xs) = ticks join xs + 1 := by
    cases k <;> first | contradiction | simp [ticks]
  unfold Timing at *
  rw [one,one] at bound
  omega

theorem choose {c : Schema.Operand} {yes no : Block} (v : Bool)
    (bound : Timing low high n [⟨.If c yes no,site,sp⟩]) :
    Timing low high (n+1) (if v then yes else no) := by
  simp only [Timing,ticks] at bound
  cases v <;> simp only [Timing,if_true,Bool.false_eq_true,if_false] <;> omega

end Makoto.S1.HostLive.StaticFlow.Sequence
