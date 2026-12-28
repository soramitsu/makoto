import HostHeapContracts

/-! Derive every regenerated body question, including call laws,
    using a proof rule justified in every model of the decoded specs.
    Existence of such a model is checked independently. -/
namespace Makoto.S1.HostReserve.VC.Package.Derived
open Schema Raw.Full HostLive
set_option autoImplicit false
set_option maxHeartbeats 5000000

abbrev Rule := Goal.Package.Defined.Derivation

def all (r : Rule) (p : Schema.Program) : Bool :=
  p.fns.all fun f => f.body.isNone || (Goal.goals p f).any fun gs => gs.all (r.check p)

def verify (r : Rule) (level : Nat → Nat) (bytes : List UInt8) : Option Schema.Program := do
  let p ← Raw.decodeAll bytes
  guard (Goal.Laws.modeled p level ∧ Calls.accepts Goal.handed p ∧ Goal.layered p ∧
    Machine.VC.NoHostBodies p ∧ Bridge.declarations p ∧ all r p)
  return p

variable {r : Rule} {level : Nat → Nat} {p : Schema.Program} {bytes : List UInt8}

theorem settled [m : Goal.Meaning] (eqs : Goal.Follows p m) (ok : all r p = true) :
    Goal.Settled p := by
  intro i f index body
  have fn := List.all_eq_true.mp ok f (List.mem_of_getElem? index)
  cases shape : f.body with
  | none => rw [shape] at body; contradiction
  | some code =>
    simp only [shape,Option.isNone_some,Bool.false_or,Option.any_eq_true] at fn
    obtain ⟨rows,made,proofs⟩ := fn
    exact ⟨rows,made,fun g mem => r.sound eqs (List.all_eq_true.mp proofs g mem)⟩

theorem fromBytes (ok : verify r level bytes = some p) :
    (∀ q, Raw.Represents bytes q ↔ q = p) ∧ (∃ m, Goal.Follows p m) ∧
    ∀ m, Goal.Follows p m → ∀ next, @AllGoals m p next ∧ @Correct m p next := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,read,_,⟨model,accepted,layer,decl,heap,proofs⟩,rfl⟩ := ok
  refine ⟨Raw.uniqueAt read,Goal.Laws.existsMeaning model,fun m eqs next => ?_⟩
  letI : Goal.Meaning := m
  have regular := Goal.Package.correctOfSettled accepted layer (settled eqs proofs)
  have checked : AllGoals _ next := finite heap (Machine.VC.Finite.generated decl regular)
  exact ⟨checked,equivalent.mp checked⟩

#print axioms fromBytes
end Makoto.S1.HostReserve.VC.Package.Derived
