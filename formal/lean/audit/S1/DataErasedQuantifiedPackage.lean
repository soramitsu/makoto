import DataErasedQuantifiedRoute
import DataRankedPackage

/-! Every defined function is checked against the goals regenerated
    from its original body with the quantified branch rule. Correctness
    concerns the original decoded package and all its executable entries. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Quantified
open Schema Interleaved Interleaved.Table
set_option autoImplicit false
set_option maxHeartbeats 5700000
set_option maxRecDepth 8192

def AllGoals (p : Program) (fuel : Nat) : Prop :=
  ∀ [m : Meaning], Follows p m → ∀ (i : Nat) f code,
    p.fns[i]? = some f → f.body = some code →
    ∃ gs, questions (table p) (layout f) (code.map atStmt) fuel = some gs ∧
      ∀ g ∈ gs, g.Valid p

variable {p : Program} {fuel : Nat} {rows : Rows} {level dep : Nat → Nat} {rule : Calls.Rule}

theorem unchanged (f : Func) : layout (rewriteFn f) = layout f := by
  simp [Function.comp_def,layout,rewriteFn,List.map_map,Option.map_map,slot]

theorem generated (made : inspect rule (rewriteProgram p) level fuel = some rows)
    (valid : ∀ [m : Meaning], Follows p m → All p rows) : AllGoals p fuel := by
  intro m follows i f code index body
  have found : (rewriteProgram p).fns[i]? = some (rewriteFn f) := by
    simp [rewriteProgram,index]
  have run : (rewriteFn f).body = some (code.map atStmt) := by simp [rewriteFn,body]
  obtain ⟨gs,mem,ok⟩ := (bodyRow made found run).2
  rw [project,unchanged] at ok
  exact ⟨gs,ok,valid follows (i,gs) mem⟩

theorem covered [m : Meaning] (facts : Follows p m) (goals : AllGoals p fuel)
    (version : wide p = wide (table p)) : Covered (table p) fuel := by
  have agree : Compatible p (table p) := ⟨rfl,version⟩
  intro i g code index body
  obtain ⟨f,slotAt,rfl⟩ := Table.restored index
  obtain ⟨raw,decl,rfl⟩ := Option.map_eq_some_iff.mp body
  obtain ⟨gs,run,ok⟩ := goals facts i f raw slotAt decl
  refine ⟨raw.map atStmt,gs,?_,run,fun o mem => (agree.valid o).mp (ok o mem)⟩
  simp [List.map_map,Function.comp_def,slot]

theorem correctOfGoals [m : Meaning] (law : Goal.Lawful rule)
    (made : inspect rule (rewriteProgram p) level fuel = some rows)
    (version : wide p = wide (table p)) (goals : AllGoals p fuel)
    (facts : Follows p m) : Package.Correct p := by
  have valid := accepted made
  have levels := layers made
  rw [project] at valid levels
  exact projectionCorrect law valid (covered facts goals version) levels version

theorem allGoals (law : Goal.Lawful rule)
    (made : inspect rule (rewriteProgram p) level fuel = some rows)
    (version : wide p = wide (table p)) (defs : grounded p dep = true)
    (goals : AllGoals p fuel) : Ranked.Correct p := by
  refine ⟨⟨_,meaningFollows defs⟩,?_,fun facts => correctOfGoals law made version goals facts⟩
  intro M N hM hN i args inside
  obtain ⟨value,truth⟩ := meaningUnique defs hM hN (dep i+1) i (by omega) inside
  exact ⟨congrFun value args,congrFun truth args⟩

def inspectAt (bs : List UInt8) (level dep : Nat → Nat) (fuel : Nat) : Option (Program × Rows) := do
  let p ← Erased.read bs
  guard (grounded p dep && wide p = wide (table p))
  let rows ← inspect (Calls.sureWith true) (rewriteProgram p) level fuel
  return (p,rows)

def verify (bs : List UInt8) (level dep : Nat → Nat) (fuel : Nat) : Option (Program × Rows) := do
  let (p,rows) ← inspectAt bs level dep fuel
  guard (Universal.complete rows)
  return (p,rows)

variable {bs : List UInt8}

theorem checked (ok : inspectAt bs level dep fuel = some (p,rows))
    (valid : ∀ [m : Meaning], Follows p m → All p rows) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ AllGoals p fuel ∧ Ranked.Correct p := by
  simp only [inspectAt,exactRead,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨_,read,_,⟨defs,version⟩,_,made,rfl,rfl⟩ := ok
  have goals : AllGoals _ fuel := generated made valid
  exact ⟨Raw.uniqueAt read,goals,allGoals (Calls.sureWithLend true) made version defs goals⟩

theorem verified (ok : verify bs level dep fuel = some (p,rows)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ AllGoals p fuel ∧ Ranked.Correct p := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨⟨_,_⟩,made,_,valid,rfl,rfl⟩ := ok
  exact checked made (fun _ => Universal.allRows valid)

#print axioms unchanged
#print axioms generated
#print axioms covered
#print axioms correctOfGoals
#print axioms allGoals
#print axioms checked
#print axioms verified
end Makoto.S1.Raw.Full.Goal.Erased.Quantified
