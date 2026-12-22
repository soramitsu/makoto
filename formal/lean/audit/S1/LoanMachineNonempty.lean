import LoanMachineProjected
import LoanMachineSchedule
import LoanMachineReached

/-! Under every schedule, a positive input actually reaches a verified
mixed return. This assertion is independent of the existential safety
certificate for the two programs. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined
open Fixture (Row)
open Sequence.Demo (atIndex)
open CoreVC.Native
open CoreVC.Native.Example.CheckedMixed
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 16000000

def Reached (p : Schema.Program) (n : Int) (x y u v : Row) (choose : Schedule) :=
  ∃ j c b e a, j < 16 ∧
    follow prog (atIndex 1) Dispatch.route choose (start n x y u v) j = some c ∧
    step prog (atIndex 1) Dispatch.route (choose j) c = some (.pop e,b) ∧
    e.target = 6 ∧ e.args = [n] ∧ e.value = n-1 ∧ c.memory.current.frame 0 = some a ∧
    ∀ s order, Sequence.Allowed order →
      let saved := actual s n a
      runStep p order saved =
        some (setSlot (setSlot saved 1 (b.memory.current.frame 0)) 5
          (some (.num .u8 (n-1))))

theorem nonempty {p : Schema.Program} {n : Int} {x y u v : Row} {t : Bridge.State}
    {steps : Nat} {w : Frame} {choose : Schedule}
    (exec : Execution p n x y u v t steps w) (pos : 0 < n ∧ n ≤ 255)
    (ok : Permitted choose) : Reached p n x y u v choose := by
  obtain ⟨j,b,e,d,early,path,edge,args⟩ := extract (first pos) .nil
  have total := exec.result.total
  obtain ⟨mem,ran,prev⟩ := Total.realizes total ok path
  rcases (Total.progress total _ _ prev).2.2 with ⟨_,terminal,_⟩ | ⟨_,l,z,verified⟩
  · cases terminal
    contradiction
  have label := (Prod.mk.inj (Option.some.inj (edge.symm.trans verified.scalar))).1
  subst l
  have st := verified.orders _ (ok j)
  obtain ⟨site,i,a,seen,_,answer,got,call⟩ := exec.everyCall _ _ _ _ _ prev (ok j) st
  have eq := (List.cons.inj (args.symm.trans seen)).1
  subst i
  rw [answer] at call
  exact ⟨j,_,_,e,a,early,ran,st,site,args,answer,got,call⟩

theorem complete :
    (∃ p, Windows.CoreBytes.Projected raw Schema.decode p) ∧
    ∀ p, Windows.CoreBytes.Projected raw Schema.decode p →
    ∀ n, 0 ≤ n ∧ n ≤ 255 → ∀ x y u v, ∃ t steps w,
      Execution p n x y u v t steps w ∧
      ∀ choose, Permitted choose →
        (follow prog (atIndex 1) Dispatch.route choose (start n x y u v) steps =
          some (last (Dispatch.input x y u v) t w)) ∧
        (∀ k > steps, follow prog (atIndex 1) Dispatch.route choose (start n x y u v) k = none) ∧
        (0 < n → Reached p n x y u v choose) := by
  refine ⟨single_core.1,?_⟩
  intro p read n dom x y u v
  obtain ⟨t,steps,w,exec⟩ := single_core.2 p read n dom x y u v
  refine ⟨t,steps,w,exec,?_⟩
  intro order ok
  have scheduled := Total.schedules exec.result.total ok
  exact ⟨scheduled.1,scheduled.2,fun pos => nonempty exec ⟨pos,dom.2⟩ ok⟩

#print axioms nonempty
#print axioms complete
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined
