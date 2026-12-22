import LoanOrderUniform
import LoanTraceSecond

/-! Each release has one common terminal state and history, chosen
before any schedule. Both use the same general transfer. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Traced.Order
open Fixture (Row)
open Sequence.Demo (atIndex)
open CoreVC.Native.Example.CheckedMixed
set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 12000000

open Sequence.Certificates
open Sequence.Certificates.Link.Combined (Certified dataCore)

def Result (p : Schema.Program) (limit n : Nat) (x y u v : Row)
    (tags : List Tag) (visits : Nat) :=
  ∃ t : State, ∃ i, Uniform p 9 limit (argument n (rows x y u v)) (some (.num .u16 n)) t i ∧
    Structured.contract n (written x y u v) (some (.num .u16 n)) t.frame ∧
    t.history.map tag = tags ∧ t.history.length = visits ∧
    (t.history.flatMap Record.events).length = 5 * visits ∧
    ((t.history.flatMap Record.events).filter direct).length = 2 * visits

theorem count : Certified ∧ ∀ p,
    Windows.CoreBytes.Projected (Identity.pack dataCore) Schema.decode p →
    ∀ n : Nat, n ≤ 255 → ∀ x y u v,
      Result p 7 n x y u v (none :: stamps n n) (n+1) := by
  obtain ⟨file,valid⟩ := certified
  refine ⟨file,?_⟩
  intro p read n fit x y u v
  cases Sequence.Certificates.Link.Combined.same_program.unique read
  obtain ⟨t,i,first,post,_,tail⟩ := valid _ read _ fit x y u v plain
  refine ⟨t,i,uniform Structured.original ?_,post,tail⟩
  intro o
  obtain ⟨u,j,next,_⟩ := valid _ read _ fit x y u v o
  obtain ⟨_,rfl,rfl⟩ := identical Structured.original first next
  exact next

theorem nested {p : Schema.Program}
    (read : Windows.CoreBytes.Projected Structured.Nested.bytes Schema.decode p)
    {n : Nat} (fit : n ≤ 255) (x y u v : Row) :
    Result p 13 n x y u v (none :: marks n n) (visits n) := by
  cases Structured.Nested.projection.unique read
  obtain ⟨t,i,first,post,tail⟩ := Traced.nested read fit x y u v plain
  have linked := Structured.Nested.linked_services
  refine ⟨t,i,uniform linked ?_,post,tail⟩
  intro o
  obtain ⟨u,j,next,_⟩ := Traced.nested read fit x y u v o
  obtain ⟨_,rfl,rfl⟩ := identical linked first next
  exact next

end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Traced.Order
