import LoanLengthsSingle
import LoanLengthsDeep
import LoanLengthsFamily

/-! Fail closed for changed source facts, stale issuer labels or malformed
bytes, each applied through the entire received Single procedure. -/
namespace Makoto.S1.Loans.Nested.Borrow.Lengths.Negative
open NativeProof Sequence.Certificates
set_option autoImplicit false
set_option maxHeartbeats 4000000

def refused (t : Ticket) :=
  verify Single.p Single.g (Single.table t) = false

theorem reject {t : Ticket}
    (bad : t.check "main::set#s0.bounds.1" "x0_values" Single.layout1 Single.limit1 = none) :
    refused t := by
  have item : checkItem Single.p Single.g (Single.table t) 5 = false := by
    rw [congrFun Single.shape t,bad]
    rfl
  change ([0,1,2,3,4,5,6].all (checkItem Single.p Single.g (Single.table t))) = false
  simp only [List.all_cons,List.all_nil,item]
  rfl

theorem stale : refused Deep.ticket1 := by
  apply reject
  cases same : Deep.ticket1.check "main::set#s0.bounds.1" "x0_values" Single.layout1 Single.limit1 with
  | none => rfl
  | some ok =>
    cases ok
    have mismatch : "main::set#s0.bounds.1" ≠ Deep.ticket1.expected.id := by decide +kernel
    exact False.elim (mismatch (select same).identity)

def stripped : Ticket := { Single.ticket1 with raw := {Single.raw1 with hyps := []} }

theorem missing : refused stripped := by
  apply reject
  cases same : stripped.check "main::set#s0.bounds.1" "x0_values" Single.layout1 Single.limit1 with
  | none => rfl
  | some ok =>
    cases ok
    have fact := (select same).original (.length ⟨0,[]⟩ 257) List.mem_cons_self
    obtain ⟨_,mem,_⟩ := fact
    exact False.elim (List.not_mem_nil mem)

def damaged : Ticket := {Single.ticket1 with file := []}

theorem empty : refused damaged := by
  apply reject
  cases same : damaged.check "main::set#s0.bounds.1" "x0_values" Single.layout1 Single.limit1 with
  | none => rfl
  | some ok =>
    cases ok
    obtain ⟨c,read,_⟩ := contents same
    have no : EvidenceRead.read damaged.file = none := by rfl
    rw [no] at read
    contradiction

end Makoto.S1.Loans.Nested.Borrow.Lengths.Negative
