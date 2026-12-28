import HostSearchExamples

/-! Full binary-search package over one canonical decode. The specification
    has a model, and every model gives the same meaning to the checked order
    predicate. No external receipt or chosen interpretation is trusted. -/
namespace Makoto.S1.Raw.Full.Goal.Search
open HostLive
set_option autoImplicit false
set_option maxHeartbeats 2000000

def accepts (p : Schema.Program) : Bool :=
  recognized p && spec p && examples p && Calls.accepts handed p && layered p &&
    table p rows && Machine.VC.NoHostBodies p && HostReserve.Bridge.declarations p

def verify (bs : Cert.Bytes) : Option Schema.Program := do
  let fuel := bs.length + 1
  let tree ← jsonAt fuel bs
  guard (Windows.CoreBytes.encode fuel tree = some (packQuick bs))
  let p ← Schema.decode tree
  guard (accepts p)
  return p

theorem checked {p : Schema.Program} {bs : Cert.Bytes} (ok : verify bs = some p) :
    (∀ q, Represents bs q ↔ q = p) ∧ accepts p = true := by
  have eq : verify bs = do
      let q ← decodeAt (bs.length+1) bs
      guard (accepts q)
      return q := by
    simp only [verify,decodeAt,packQuickEq,bind_assoc]
  rw [eq] at ok
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨q,read,_,pass,rfl⟩ := ok
  exact ⟨uniqueAt read,pass⟩

theorem run [m : Meaning] {p : Schema.Program} (ok : accepts p = true) (eqs : Follows p m) :
    (∃ qs, SpecQuestions.goals p 0 = some qs ∧ ∀ q ∈ qs, q.obligation.Valid p) ∧
    ExampleGoals.Scalar.Verified p ∧ Settled p ∧
    ∀ next, HostReserve.VC.Package.AllGoals p next ∧ HostReserve.VC.Package.Correct p next := by
  simp only [accepts,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨decl,questions⟩,samples⟩,calls⟩,levels⟩,rows⟩,hosts⟩,heap⟩ := ok
  have model := exactModel decl eqs
  have settled := complete model rows
  have goal := Machine.VC.Finite.generated hosts (Package.correctOfSettled calls levels settled)
  exact ⟨specSound model questions,exampleSound model samples,settled,fun _ =>
    ⟨HostReserve.VC.Package.finite heap goal,
     HostReserve.VC.Package.equivalent.mp (HostReserve.VC.Package.finite heap goal)⟩⟩

theorem certified {p : Schema.Program} {bs : Cert.Bytes} (ok : verify bs = some p) :
    (∀ q, Represents bs q ↔ q = p) ∧ (∃ m, Follows p m) ∧ ∀ [m : Meaning], Follows p m →
      (∃ qs, SpecQuestions.goals p 0 = some qs ∧ ∀ q ∈ qs, q.obligation.Valid p) ∧
      ExampleGoals.Scalar.Verified p ∧ Settled p ∧
      ∀ next, HostReserve.VC.Package.AllGoals p next ∧ HostReserve.VC.Package.Correct p next := by
  obtain ⟨unique,accepted⟩ := checked ok
  refine ⟨unique,existsModel ?_,fun h => run accepted h⟩
  simp only [accepts,Bool.and_eq_true] at accepted
  exact accepted.1.1.1.1.1.1.1

end Makoto.S1.Raw.Full.Goal.Search
