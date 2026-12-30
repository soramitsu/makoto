import HostMixedShutdownGuardsWatch
import DataFullOps

/-! Recover loop data from checked Core slots, not the advice
    supplied to the control interpreter. Only body entries need
    a sample, so a short-circuited parser guard can always exit. -/
namespace Makoto.S1.Raw.EchoBudget.Guards
open Schema
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Raw.Full

def numberAt (s : Store) (i : Nat) (ty : IntTy) : Option Nat := do
  let .node (.number x t) [] ← s.locals[i]? | none
  guard (t == ty && decide (0 ≤ x))
  return x.toNat

def sample (s : Store) : Nat → Nat → Nat → Option Sample
  | 7,3,7 => do return .receive (← numberAt s 6 .U64)
  | 7,22,19 => do return .drain (← numberAt s 5 .Usize)
  | 5,1,5 => do return .send (← numberAt s 4 .Usize) (← numberAt s 2 .Usize)
  | 6,4,7 => do return .shift (← numberAt s 6 .Usize) (← numberAt s 5 .Usize)
  | 20,1,5 => do
    guard ((← numberAt s 1 .Usize) == bytes)
    return .frame (← numberAt s 2 .Usize)
  | _,_,_ => none

def read (s : Store) (fid site : Nat) (cond : Operand) : Option Sample := do
  let .Copy flag := cond | none
  let x ← sample s fid site flag
  guard (decide (s.locals[flag]? = some (bit x.take)))
  return x

variable {s : Store} {i n k fid site : Nat} {ty : IntTy} {x : Sample} {cond : Operand}

theorem natural (hit : s.locals[i]? = some (number n ty)) :
    numberAt s i ty = some n := by
  simp [numberAt,hit,number,guard]

theorem readBack (hit : read s fid site cond = some x) :
    ∃ flag, cond = .Copy flag ∧ s.locals[flag]? = some (bit x.take) ∧
      sample s fid site flag = some x := by
  cases cond <;> try contradiction
  simp only [read,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at hit
  obtain ⟨value,atSite,_,ok,rfl⟩ := hit
  exact ⟨_,rfl,by simpa [guard] using ok,atSite⟩

#print axioms natural
#print axioms readBack
end Makoto.S1.Raw.EchoBudget.Guards
