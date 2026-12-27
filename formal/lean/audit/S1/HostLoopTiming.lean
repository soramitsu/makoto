import HostLoopAction

/-! A clock allowance for ranked loops without breaks. The loop costs a
    tick at entry and a tick for each attempt at its head. After at most
    2^64 back edges, there may still be a final guard and an early return.
    Counting the suffix even on early returns gives an upper bound. -/
namespace Makoto.S1.HostLive.StaticFlow.Repeat
open Schema Raw
set_option autoImplicit false

def duration : Block → Nat
  | [] => 0
  | ⟨.While head _ _ _ body _,_,_⟩::xs =>
    1 + (2^64+1) * (1 + duration head + duration body) + duration xs
  | ⟨.If _ yes no,_,_⟩::xs =>
    1 + max (duration yes) (duration no) + duration xs
  | _::xs => 1 + duration xs

def roundCost (l : Raw.Loop) := 1 + duration l.head + duration l.body
def topCost (l : Raw.Loop) (m : Nat) := (m+1) * roundCost l
def guardCost (l : Raw.Loop) (m : Nat) := duration l.body + m * roundCost l

variable {xs yes no head body : Block} {a : Stmt} {c : Schema.Operand}
  {o : Option Schema.Operand} {site : Nat} {sp : Schema.Span} {hint : Bool}
  {invs : List Clause} {dec : List Spec} {l : Raw.Loop} {m k : Nat}

theorem durationTail : 1 + duration xs ≤ duration (a::xs) := by
  obtain ⟨kind,_,_⟩ := a
  cases kind <;> simp only [duration] <;> omega

theorem durationReturn : duration [⟨.Return o,site,sp⟩] = 1 := by
  simp [duration]

theorem durationIf (v : Bool) :
    1 + duration (if v then yes else no) + duration xs ≤
      duration (⟨.If c yes no,site,sp⟩::xs) := by
  cases v <;> simp only [duration,if_true,Bool.false_eq_true,if_false] <;> omega

theorem durationLoop :
    1 + topCost ⟨site,head,c,invs,dec,body⟩ (2^64) + duration xs =
      duration (⟨.While head c invs dec body hint,site,sp⟩::xs) := by
  rw [duration]
  rfl

theorem topCost_eq : 1 + duration l.head + guardCost l m = topCost l m := by
  rw [topCost,guardCost,Nat.succ_mul,roundCost]
  omega

theorem guardCost_eq : duration l.body + m * roundCost l = guardCost l m := rfl

theorem backCost (less : k < m) : topCost l k ≤ m * roundCost l :=
  Nat.mul_le_mul_right (roundCost l) less

end Makoto.S1.HostLive.StaticFlow.Repeat
