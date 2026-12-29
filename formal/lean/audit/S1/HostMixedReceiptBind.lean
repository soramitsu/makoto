import HostMixedReceiptObserved
import HostMixedReceiptBranchType

/-! Capture-free substitution for integer indices. Match the precise
    binding identity. Refuse nested binders and unfamiliar term forms,
    preserving every range test around each selected read. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Indexed

def bind (i : Nat) (x : Term) : Term → Option Term
  | .var (.bound j) => if i = j then some x else none
  | .var (.free k t) => some (.var (.free k t))
  | .int z => some (.int z)
  | .prop b => some (.prop b)
  | .node ty l .nil => some (.node ty l .nil)
  | .bin op a b => do return .bin op (← bind i x a) (← bind i x b)
  | .not a => (.not ·) <$> bind i x a
  | .neg a => (.neg ·) <$> bind i x a
  | .test k a => (.test k ·) <$> bind i x a
  | .len a => (.len ·) <$> bind i x a
  | .get ty a b => do return .get ty (← bind i x a) (← bind i x b)
  | _ => none

variable [Meaning] {p : Schema.Program} {ρ σ : Valuation} {b : Nat}
    {x t u : Term} {d : Image}

theorem replaced (ok : bind b x t = some u)
    (names : ∀ i ty, Raw.Full.Goal.Name.free i ty ∈ t.free →
      σ (.free i ty) = ρ (.free i ty))
    (value : x.sem p σ = (d,False)) : u.sem p σ = t.sem p (ρ.with (.bound b) d) := by
  induction t generalizing u <;> try contradiction
  case var v =>
    cases v with
    | bound j =>
      by_cases h : b = j
      · subst j
        simp only [bind,if_true,Option.some.injEq] at ok
        subst u
        simpa only [Term.sem,Valuation.with,if_true] using value
      simp [bind,h] at ok
    | free i ty =>
      cases Option.some.inj ok
      simp only [Term.sem,Valuation.with,names i ty (by simp [Term.free])]
      rfl
  case int => cases Option.some.inj ok; rfl
  case prop => cases Option.some.inj ok; rfl
  case node ty l a _ =>
    cases a <;> try contradiction
    cases Option.some.inj ok; rfl
  case bin op a b ih jh =>
    simp only [bind,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨_,left,_,right,rfl⟩ := ok
    have lhs := ih left fun i ty h => names i ty (List.mem_append_left _ h)
    have rhs := jh right fun i ty h => names i ty (List.mem_append_right _ h)
    simp only [Term.sem,lhs,rhs]
  case get ty a b ih jh =>
    simp only [bind,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨_,left,_,right,rfl⟩ := ok
    have lhs := ih left fun i ty h => names i ty (List.mem_append_left _ h)
    have rhs := jh right fun i ty h => names i ty (List.mem_append_right _ h)
    simp only [Term.sem,lhs,rhs]
  all_goals
    rename_i ih
    obtain ⟨_,part,rfl⟩ := Option.map_eq_some_iff.mp ok
    simp only [Term.sem,ih part names]

end Receipts.Indexed

#print axioms Receipts.Indexed.replaced
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
