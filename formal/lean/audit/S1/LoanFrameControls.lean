import LoanFrameReleased

/-! An unreachable bad store cannot affect the sentinel. Reversing
the branch makes the typing obligations fail. The unchecked operation
does overwrite the slot. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Footprint
open Fixture (Row)
open Sequence.Demo (atIndex)
open CoreVC.Native.Example.CheckedMixed
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 12000000

namespace Samples

def test : Structured.Code := .branch 4 (.run [.zero16 6]) (.run [.zero16 77])

def initial (b : Bool) : Frame
  | 4 => some (.scalar (.flag b))
  | 6 => some (.num .u16 13)
  | 77 => some (.num .u16 41)
  | _ => none

def post : Structured.Goal
  | .normal,s => s 6 = some (.num .u16 0)
  | _,_ => False

theorem chosen : Structured.vc Structured.locals test post (initial true) :=
  ⟨true,⟨rfl,rfl⟩,⟨by decide,.Int .U16,rfl,rfl,by decide,by decide⟩,rfl⟩

theorem refused : ¬ Structured.vc Structured.locals test post (initial false) := by
  rintro ⟨b,⟨_,flag⟩,after⟩
  have eq : b = false := by
    cases b
    · rfl
    simp [initial] at flag
  subst b
  have write : Structured.Write Structured.locals 77 (.num .u16 0) := after.1
  have beyond : ¬ 77 < Structured.locals.slots.length := by decide
  exact beyond (destination write).2

theorem sentinel (o : Nat → Structured.Choice) (z : Stack Frame)
    (path : Control.Path (Control.tick (Structured.machine merged) o)
      (.enter test [] (initial true) 0) z) :
    untouched 77 test = false ∧ state z 77 = some (.num .u16 41) := by
  refine ⟨rfl,?_⟩
  apply unwritten (structured Structured.original) path
  intro a _ before _ _ op mem
  have edge := reached Structured.original chosen before
  apply Bool.eq_false_iff.mpr
  intro yes
  have upper := (in_range (List.all_eq_true.mp edge op mem) yes).2.1
  exact (by decide : ¬ 77 < Structured.locals.slots.length) upper

theorem actual_write (o : Nat → Structured.Choice) :
    let start := Control.Config.enter test [] (initial false) 0
    let finish := Control.Config.unwind
      (Control.proceed (setSlot (initial false) 77 (some (.num .u16 0))) 1) []
    Change id 77 (Control.tick (Structured.machine merged) o) start finish := by
  have ran : Control.eval (Structured.machine merged) o 2 test (initial false) 0 =
      some (Control.proceed (setSlot (initial false) 77 (some (.num .u16 0))) 1) := rfl
  exact changed (structured Structured.original) (Control.simulation [] ran) (by
    change some (Value.num .u16 0) ≠ some (Value.num .u16 41)
    simp [Value.num])

theorem bounds :
    allowed Structured.locals (.zero16 0) = false ∧
    allowed Structured.locals (.increment 1 3) = false ∧
    allowed Structured.locals (.positive 7 2) = false ∧
    allowed Structured.locals (.copy 77 0) = false ∧
    allowed ⟨[],.Unit⟩ .dispatch = false ∧
    allowed ⟨[.Unit,.Unit,.Unit,.Unit,.Unit],.Unit⟩ .step = false := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Samples

end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Footprint
