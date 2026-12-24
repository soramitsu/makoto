import LoanMachineDispatch
import CoreVCMixedCaller
import BorrowCertLinked

/-! Closed instances. These compose the Count and indexed ownership
releases. The subsequent combined-source module checks a distinct single
program with both scalar and borrowed formal parameters. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Dispatch
open Fixture
open Sequence.Demo (atIndex initiated)
open Sequence.Certificates
open CoreVC.Native.Example.CheckedMixed
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 16000000

theorem proved {k : Nat} (small : k < 6) : Sequence.Entire (atIndex k) := by
  obtain ⟨_,_,_,_,bound⟩ := Link.verified small
  exact bound.release.execution.2.2.2.2

def caller : CoreVC.Native.Machine.Config :=
  ⟨[.block entry statements.dropLast],Bridge.initial []⟩

theorem released {k : Nat} (small : k < 6) (x y u v : Row) :
    Runs prog (atIndex k) route domain (input x y u v) borrower caller result := by
  obtain ⟨es,good,runAll⟩ := all_calls
  exact run (proved small) x y u v rfl (CoreVC.Native.Machine.resume
    ((runAll result es).mpr ⟨rfl,rfl⟩) good [] ⟨0,.halted⟩)

def procedureStart (n : Int) : CoreVC.Native.Machine.Config :=
  ⟨[.block count decl.stmts],Bridge.initial [n]⟩

theorem scalar (n : Int) (h : 0 ≤ n ∧ n ≤ 255) :
    ∃ t, CoreVC.Calls.Answer count decl [n] t n ∧
      CoreVC.Native.Machine.Safe prog t (procedureStart n) := by
  have notMain : prog.entry ≠ some 5 := by decide +kernel
  have fn : prog.fns[5]? = some count := by core_refl
  have read : CoreVC.body count = some decl := by core_refl
  obtain ⟨t,z,es,ans,good,all⟩ := CoreVC.Native.FullTrace.procedure CoreVC.Native.Example.CheckedMixed.entire.1
    (by decide) notMain fn read (admitted n h)
  have post := ans.2.2.1
  have same := ans.2.2.2.2 0 (by rw [show count.params.length = 1 by core_refl]; decide)
  rw [show decl.post = [.bin .eq .result (.localVar 0)] by core_refl] at post
  simp [CoreVC.TrueAt,CoreVC.eval,Bridge.compute,same,Bridge.initial] at post
  subst z
  exact ⟨t,ans,CoreVC.Native.Machine.resume ((all t es).mpr ⟨rfl,rfl⟩) good [] ⟨0,.halted⟩⟩

theorem count_all {k : Nat} (small : k < 6) (n : Int) (h : 0 ≤ n ∧ n ≤ 255) (x y u v : Row) :
    ∃ t, CoreVC.Calls.Answer count decl [n] t n ∧
      Runs prog (atIndex k) route domain (input x y u v) borrower (procedureStart n) t := by
  obtain ⟨t,ans,fin⟩ := scalar n h
  exact ⟨t,ans,run (proved small) x y u v rfl fin⟩

theorem indices (k : Nat) : (∃ r p, Link.Bound k r p) ↔ k < 6 := by
  constructor
  · rintro ⟨_,_,h⟩
    exact (exactDomain k).mp ⟨_,h.release⟩
  · intro small
    obtain ⟨r,p,_,_,h⟩ := Link.verified small
    exact ⟨r,p,h⟩

#print axioms released
#print axioms count_all
#print axioms indices
end Makoto.S1.Loans.Nested.Borrow.Joint.Dispatch
