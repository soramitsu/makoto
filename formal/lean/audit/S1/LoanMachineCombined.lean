import LoanMachineSource
import LoanMachineCount
import LoanMachineRows

/-! One combined production Core. The scalar control projection schedules
the array calls. Each reached step return agrees with an execution using
the unprojected arguments and actual call destination, including the
dispatch before the subtraction. The final dispatch applies even when
the loop executes zero times. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined
open Fixture (Row)
open Sequence.Demo (atIndex)
open CoreVC.Native
open CoreVC.Native.Example.CheckedMixed
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 14000000

variable {n : Int} {x y u v : Row} {t : Bridge.State} {steps : Nat} {w : Frame}

def start (n : Int) (x y u v : Row) :=
  initial (Dispatch.procedureStart n) (Dispatch.input x y u v)

def Paired (n : Int) (x y u v : Row) (t : Bridge.State) (steps : Nat) (w : Frame) :=
  Total prog (atIndex 1) Dispatch.route Dispatch.domain (Dispatch.input x y u v)
    Dispatch.borrower (Dispatch.procedureStart n) t steps w

/-- A relation on observable scalar and borrowed states. Call destination
5 is a fresh temporary of this loop iteration. All other caller slots
outside the loan and that temporary are unchanged by the physical call. -/
def ReturnSite (c b : Config) (e : Entry.Event) :=
  e.target = 6 ∧
  ∃ j a, e.args = [j] ∧ (0 < j ∧ j ≤ 255) ∧ e.value = j-1 ∧
    c.memory.current.frame 0 = some a ∧
    ∀ s order, Sequence.Allowed order →
      let saved := actual s j a
      call order saved =
        some (setSlot (setSlot saved 1 (b.memory.current.frame 0)) 5
          (some (.num .u8 e.value)))

theorem calls (ok : Paired n x y u v t steps w) {m : Nat} {c b : Config}
    {e : Entry.Event} {o : Choice}
    (path : Prefix prog (atIndex 1) Dispatch.route (start n x y u v) m c)
    (perm : Allowed o) (edge : step prog (atIndex 1) Dispatch.route o c = some (.pop e,b)) :
    ReturnSite c b e := by
  have good := Total.every ok path perm edge
  obtain ⟨site,j,args,fit,answer⟩ := reached path good
  obtain ⟨i,k,a,d,before,after⟩ := pop_slot good.memory
  refine ⟨site,j,rows i k a d,args,fit,answer,?_,?_⟩
  · rw [before]
    rfl
  · intro s order allowed
    rw [answer,after]
    exact executed _ _ _ _ _ fit allowed

structure Result (n : Int) (x y u v : Row) (t : Bridge.State) (steps : Nat) (w : Frame) : Prop where
  scalar : CoreVC.Calls.Answer count decl [n] t n
  total : Paired n x y u v t steps w
  stepCalls : ∀ m c b e o, Prefix prog (atIndex 1) Dispatch.route (start n x y u v) m c →
    Allowed o → step prog (atIndex 1) Dispatch.route o c = some (.pop e,b) → ReturnSite c b e
  finalCall : ∃ r, w 0 = some r ∧ ∀ s order, Sequence.Allowed order →
    fire order (bindArray s r) = some (bindArray (bindArray s r) (written x y u v))

theorem count_result (n : Int) (dom : 0 ≤ n ∧ n ≤ 255) (x y u v : Row) :
    ∃ t steps w, Result n x y u v t steps w := by
  obtain ⟨t,ans,steps,w,total⟩ := Dispatch.count_all (k := 1) (by decide) n dom x y u v
  exact ⟨t,steps,w,ans,total,fun _ _ _ _ _ => calls total,final_dispatch total⟩

/-- This is a phased semantics for the recognized projection. The
normalized scalar program and borrower graph are independently replayed
from their own native releases. The full merged Core must agree with
both, and all three mixed call sites must decode to the expected plans. -/
theorem production :
    Windows.CoreBytes.Projected raw Schema.decode merged ∧ Corresponds merged prog ∧
    Sequence.Entire (atIndex 1) ∧
    (∀ n, 0 ≤ n ∧ n ≤ 255 → ∀ x y u v, ∃ t steps w, Result n x y u v t steps w) :=
  ⟨projected,linked,Dispatch.proved (by decide),count_result⟩

#print axioms calls
#print axioms count_result
#print axioms production
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined
