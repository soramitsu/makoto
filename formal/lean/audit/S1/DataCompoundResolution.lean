import DataErasedCompoundEvidence
import DataRankedPhasePackage

/-! Infer phases for recursive specifications separately from the
    layers of executable calls and from the depth of ghost branches. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5500000

inductive Resolution where
  | layers (dep : Nat → Nat)
  | phases (base : Ranked.Plan) (depth : Nat)

def accepts (p : Program) : Resolution → Bool
  | .layers dep => grounded p dep
  | .phases u k => Ranked.Phase.check p (Ranked.Phase.Search.infer p u k) k

variable {bs : List UInt8} {level : Nat → Nat} {cert : Resolution}
    {fuel n : Nat} {p : Program} {rows : Rows}

theorem phases {u : Ranked.Plan} {k : Nat} :
    accepts p (.phases u k) = true ↔ ∃ a, Ranked.Phase.check p ⟨u,a⟩ k = true :=
  Ranked.Phase.Search.exactSearch

theorem interpretation (checked : accepts p cert = true) :
    (∃ m, Follows p m) ∧
    ∀ M N, Follows p M → Follows p N → ∀ i args, i < p.specFns.length →
      @Meaning.value M i args = @Meaning.value N i args ∧
      @Meaning.truth M i args = @Meaning.truth N i args := by
  cases cert with
  | layers dep =>
    refine ⟨⟨_,meaningFollows (level := dep) checked⟩,?_⟩
    intro M N hM hN i args inside
    obtain ⟨value,truth⟩ := meaningUnique (level := dep) checked hM hN (dep i+1) i (by omega) inside
    exact ⟨congrFun value args,congrFun truth args⟩
  | phases u k =>
    have order : Ranked.Controlled p (Ranked.Phase.order p (Ranked.Phase.Search.infer p u k)) := Ranked.Phase.controlled (p := p) (u := Ranked.Phase.Search.infer p u k) (n := k) checked
    exact ⟨⟨_,Ranked.follows order⟩,fun _ _ => Ranked.unique order⟩

def inspect (bs : List UInt8) (level : Nat → Nat) (cert : Resolution) (fuel : Nat) :
    Option (Program × Rows) := do
  let p ← Erased.read bs
  guard (accepts p cert && wide p = wide (table p))
  let rows ← Table.inspect (Calls.sureWith true) (Quantified.rewriteProgram p) level fuel
  return (p,rows)

theorem layers {dep : Nat → Nat} : inspect bs level (.layers dep) fuel =
    Quantified.inspectAt bs level dep fuel := rfl

theorem inspection :
    inspect bs level cert fuel = some (p,rows) ↔
      Erased.read bs = some p ∧ accepts p cert = true ∧ wide p = wide (table p) ∧
      Table.inspect (Calls.sureWith true) (Quantified.rewriteProgram p) level fuel = some rows := by
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨_,read,_,⟨defs,version⟩,_,made,rfl,rfl⟩
    exact ⟨read,defs,version,made⟩
  · rintro ⟨read,defs,version,made⟩
    exact ⟨p,read,(),⟨defs,version⟩,rows,made,rfl,rfl⟩

#print axioms phases
#print axioms interpretation
#print axioms layers
#print axioms inspection
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive
