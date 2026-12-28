import HostLedgerLoop
import HostLedgerPost
import HostLedgerDecl

/-! Repeat the original call laws through SumLaw.valid, and prove
    every other body question using the corresponding premises of
    the generated obligation, independently of those two laws. -/
namespace Makoto.S1.HostReserve.VC.Package.Ledger
open Schema Raw Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192


def groups := callers ++ guards ++ [debitSafe,carried,creditSafe,success]

def accepts (p : Schema.Program) (g : Obligation) : Bool :=
  recognized p && (SumLaw.accepts p g || groups.any (·.check g))

variable {p : Schema.Program} {g : Obligation} {bytes : List UInt8}

theorem valid [m : Meaning] (eqs : Follows p m) (ok : accepts p g = true) : g.Valid p := by
  simp only [accepts,Bool.and_eq_true,Bool.or_eq_true,List.any_eq_true] at ok
  obtain ⟨seen,law | ⟨u,mem,hit⟩⟩ := ok
  · exact SumLaw.valid eqs law
  apply Group.sound hit
  simp only [groups,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with (fn | gate) | rfl | rfl | rfl | rfl
  · exact callersValid u fn
  · exact guardsValid u gate
  · exact debitValid
  · exact carriedValid
  · exact creditValid
  · exact successValid eqs seen

def rule : Derived.Rule := ⟨accepts,fun eqs ok => valid eqs ok⟩
def verify (bytes : List UInt8) := Derived.verify rule id bytes

theorem fromBytes (ok : verify bytes = some p) :
    (∀ q, Raw.Represents bytes q ↔ q = p) ∧ (∃ m, Follows p m) ∧
    ∀ m, Follows p m → ∀ next, @AllGoals m p next ∧ @Correct m p next :=
  Derived.fromBytes ok

def complete (bytes : List UInt8) : Option Schema.Program := do
  let p ← verify bytes
  guard (declarations p)
  return p

theorem certified (ok : complete bytes = some p) :
    (∀ q, Raw.Represents bytes q ↔ q = p) ∧ (∃ m, Follows p m) ∧
    ∀ m, Follows p m → @Declarations m p ∧
      ∀ next, @AllGoals m p next ∧ @Correct m p next := by
  simp only [complete,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,read,_,accepted,rfl⟩ := ok
  obtain ⟨unique,model,core⟩ := fromBytes read
  exact ⟨unique,model,fun _ eqs => ⟨proved eqs accepted,core _ eqs⟩⟩

#print axioms certified
end Makoto.S1.HostReserve.VC.Package.Ledger
