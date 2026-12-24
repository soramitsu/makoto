import LoanFrameTyped
import LoanOrderReleased

/-! Both released counters satisfy the same frame theorem. Compute the
exact static set of destinations from each decoded body. Every slot
outside that set is preserved at every reachable configuration. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Footprint
open Fixture (Row)
open Sequence.Demo (atIndex)
open CoreVC.Native.Example.CheckedMixed
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 12000000

open Sequence.Certificates
open Sequence.Certificates.Link.Combined (Certified dataCore)

def Scope (p : Schema.Program) (limit width : Nat) :=
  ∃ code, Structured.decode p 9 limit = some code ∧
    (∀ i, untouched i code = true ↔ i = 0 ∨ width ≤ i) ∧
    ∀ n : Nat, n ≤ 255 → ∀ x y u v,
      Guarded p 9 limit (argument n (rows x y u v)) (Structured.contract n (written x y u v))

theorem count_slots (i : Nat) :
    untouched i Structured.count = true ↔ i = 0 ∨ 7 ≤ i := by
  simp [Structured.count,Loop.code,untouched,writes]
  omega

theorem nested_slots (i : Nat) :
    untouched i Structured.Nested.body = true ↔ i = 0 ∨ 9 ≤ i := by
  simp [Structured.Nested.body,Structured.Nested.inner,Loop.code,untouched,writes]
  omega

theorem count : Certified ∧ ∀ p,
    Windows.CoreBytes.Projected (Identity.pack dataCore) Schema.decode p → Scope p 7 7 := by
  refine ⟨Traced.Order.count.1,?_⟩
  intro p read
  cases Sequence.Certificates.Link.Combined.same_program.unique read
  refine ⟨_,Structured.actual,count_slots,?_⟩
  intro n fit x y u v
  exact well_scoped Structured.original (Structured.derive fit x y u v) rfl

theorem nested {p : Schema.Program}
    (read : Windows.CoreBytes.Projected Structured.Nested.bytes Schema.decode p) :
    Scope p 13 9 := by
  cases Structured.Nested.projection.unique read
  refine ⟨_,Structured.Nested.parsed,nested_slots,?_⟩
  intro n fit x y u v
  exact well_scoped Structured.Nested.linked_services (Structured.Nested.nested_valid fit x y u v) rfl

theorem preserved {p : Schema.Program} {limit width : Nat} (scope : Scope p limit width)
    {n : Nat} (fit : n ≤ 255) (x y u v : Row) {j : Nat} (away : j = 0 ∨ width ≤ j) :
    let s := argument n (rows x y u v)
    ∃ code, Structured.decode p 9 limit = some code ∧
      (∀ o z, Control.Path (Control.tick (Structured.machine p) o) (.enter code [] s 0) z →
        state z j = s j) ∧
      (∀ o z, Control.Path (Control.tick (Traced.model p) o) (.enter code [] ⟨s,[]⟩ 0) z →
        (state z).frame j = s j) := by
  obtain ⟨c,read,mask,ok⟩ := scope
  obtain ⟨body,found,_,first,second⟩ := (ok n fit x y u v).1.observed
  cases Option.some.inj (read.symm.trans found)
  have clear := (mask j).mpr away
  exact ⟨_,read,fun _ _ path => (first _ _ path _).1 clear,
    fun _ _ path => (second _ _ path _).1 clear⟩

end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Footprint
