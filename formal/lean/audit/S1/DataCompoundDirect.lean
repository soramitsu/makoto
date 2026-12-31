import DataCompoundSemantics

/-! The automatic proof route accepts exactly when some phase
    assignment works and all the original row checks succeed. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5500000

variable {bs : List UInt8} {level : Nat → Nat} {cert : Resolution}
    {fuel n : Nat} {p : Program} {rows : Rows}

def verify (bs : List UInt8) (level : Nat → Nat) (cert : Resolution) (fuel n : Nat) :
    Option (Program × Rows) := do
  let (p,rows) ← inspect bs level cert fuel
  guard (declarations p)
  guard ((SourceProof.regular rows).all fun item => item.2.all admits)
  guard (discharged p n (infer p rows) rows)
  return (p,rows)

theorem original {dep : Nat → Nat} :
    verify bs level (.layers dep) fuel n = verifyAuto bs level dep fuel n := rfl

theorem verified (ok : verify bs level cert fuel n = some (p,rows)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧
    (∀ m, @SourceProof.Proved m p ∧ @All m p rows) ∧
    Quantified.AllGoals p fuel ∧ Ranked.Correct p := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨⟨p,rows⟩,made,_,decl,_,ordinary,_,calls,rfl,rfl⟩ := ok
  have regular : ∀ m, @All m p (SourceProof.regular rows) :=
    fun _ _ mem _ hit => valid (List.all_eq_true.mp (List.all_eq_true.mp ordinary _ mem) _ hit)
  obtain ⟨read,goals,correct⟩ := caller made (fun _ => declared decl) (fun _ => regular _) calls
  refine ⟨read,fun m => ?_,goals,correct⟩
  letI := m
  exact ⟨declared decl,discharge (declared decl) calls (regular _)⟩

theorem accepted {u : Ranked.Plan} {k : Nat} :
    verify bs level (.phases u k) fuel n = some (p,rows) ↔
      Erased.read bs = some p ∧ (∃ a, Ranked.Phase.check p ⟨u,a⟩ k = true) ∧
      wide p = wide (table p) ∧
      Table.inspect (Calls.sureWith true) (Quantified.rewriteProgram p) level fuel = some rows ∧
      declarations p = true ∧
      ((SourceProof.regular rows).all fun item => item.2.all admits) = true ∧
      discharged p n (infer p rows) rows = true := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨_,_⟩,made,_,decl,_,ordinary,_,calls,rfl,rfl⟩
    obtain ⟨read,defs,version,scan⟩ := inspection.mp made
    exact ⟨read,phases.mp defs,version,scan,decl,ordinary,calls⟩
  · rintro ⟨read,defs,version,scan,decl,ordinary,calls⟩
    exact ⟨(p,rows),inspection.mpr ⟨read,phases.mpr defs,version,scan⟩,
      (),decl,(),ordinary,(),calls,rfl,rfl⟩

#print axioms original
#print axioms verified
#print axioms accepted
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Compound.Recursive
