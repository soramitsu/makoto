import DataErasedQuantifiedChoice
import DataErasedAlternative

/-! Only a proof within an AssertForall uses the extended rule. Traverse
    all executable blocks and all nested proofs. The static projection
    retains the original program, proof sites, tick counts and contracts. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Quantified
open Schema Interleaved Interleaved.Table
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

mutual
def proofAt (inside : Bool) : GhostKind → GhostKind
  | .AssertForall bs g a xs => .AssertForall bs g a (proofs true xs)
  | .AssertBy a xs => .AssertBy a (proofs inside xs)
  | .If c a b => .If c (proofs inside a) (proofs inside b)
  | .Match c as =>
    if inside then lower c (choices true as) else .Match c (choices false as)
  | k => k

def proofs (inside : Bool) : List GhostStmt → List GhostStmt
  | [] => []
  | ⟨k,j,s⟩::rest => ⟨proofAt inside k,j,s⟩::proofs inside rest

def choices (inside : Bool) : List GhostArm → List GhostArm
  | [] => []
  | ⟨pat,xs⟩::rest => ⟨pat,proofs inside xs⟩::choices inside rest
end

theorem original {value : Image} {as : List GhostArm} {picked : Script}
    (hit : First value (choices true as) picked) :
    ∃ steps, First value as steps ∧ picked = proofs true steps := by
  induction as generalizing picked with
  | nil => cases hit
  | cons arm rest ih =>
    obtain ⟨pat,xs⟩ := arm
    rw [choices] at hit
    cases hit with
    | here ok => exact ⟨xs,.here ok,rfl⟩
    | later skip found =>
      obtain ⟨steps,yes,eq⟩ := ih found
      exact ⟨steps,.later skip yes,eq⟩

mutual
def atStmt : Stmt → Stmt
  | ⟨.Ghost k,j,s⟩ => ⟨.Ghost (proofAt false k),j,s⟩
  | ⟨.If c a b,j,s⟩ => ⟨.If c (block a) (block b),j,s⟩
  | ⟨.Switch o as,j,s⟩ => ⟨.Switch o (arms as),j,s⟩
  | ⟨.While h c inv dec b flag,j,s⟩ =>
    ⟨.While (block h) c inv dec (block b) flag,j,s⟩
  | x => x

def block : List Stmt → List Stmt
  | [] => []
  | x::xs => atStmt x :: block xs

def arms : List SwitchArm → List SwitchArm
  | [] => []
  | ⟨pat,xs⟩::rest => ⟨pat,block xs⟩::arms rest
end

def rewriteFn (f : Func) : Func := {f with body := f.body.map (·.map atStmt)}
def rewriteProgram (p : Program) : Program := {p with fns := p.fns.map rewriteFn}

mutual
theorem slot (x : Stmt) : slotOf (atStmt x) = slotOf x := by
  obtain ⟨kind,j,s⟩ := x
  cases kind <;> first | rfl | skip
  case Ghost k => cases k <;> rfl
  case If c a b => simp only [atStmt,slotOf,blockSlots a,blockSlots b]
  case Switch o as => simp only [atStmt,slotOf,armSlots as]
  case While h c inv dec b flag => simp only [atStmt,slotOf,blockSlots h,blockSlots b]

theorem blockSlots (xs : List Stmt) : slotsOf (block xs) = slotsOf xs := by
  cases xs with
  | nil => rfl
  | cons x xs => simp only [block,slotsOf,slot x,blockSlots xs]

theorem armSlots (as : List SwitchArm) : slotArms (arms as) = slotArms as := by
  cases as with
  | nil => rfl
  | cons a rest =>
    obtain ⟨pat,xs⟩ := a
    simp only [arms,slotArms,blockSlots xs,armSlots rest]
end

theorem project (p : Program) : table (rewriteProgram p) = table p := by
  have same : layout ∘ rewriteFn = layout := by
    funext f
    simp [Function.comp_def,layout,rewriteFn,List.map_map,Option.map_map,slot]
  simp only [table,rewriteProgram,List.map_map,same]

/-- Successful generation at a match in a quantified proof necessarily
    checked the first matching *original* source arm. The selected facts
    are valid at the opened binders and its goals occur in the full row. -/
theorem sourceArm [Meaning] {p : Program} {under : Universal.Recur}
    {ρ : Valuation} {E : Env} {S : Scope} {v : View} {σ : Sym} {total : Bool}
    {c : Spec} {as : List GhostArm} {j : Nat} {sp : Span} {rest : Script} {d : Added}
    (calls : Universal.Reliable p under) (ready : Universal.Ready p ρ E S v)
    (value : Bool) (input : mean p v c = .bool value)
    (made : Universal.gather p under σ E
      (proofs true (⟨.Match c as,j,sp⟩ :: rest)) S = some d)
    (valid : Sound p total d.goals) :
    c.ty = .Bool ∧ ∃ t proof arm, render p E true c = some t ∧ First (mean p v c) as arm ∧
      Universal.gather p under σ E (proofs true arm) (S.assume [if value then t else t.not]) = some proof ∧
      (∀ g ∈ proof.goals, g ∈ d.goals) ∧ ∀ x ∈ proof.facts, x.holds p ρ := by
  simp only [proofs,proofAt,if_true] at made
  cases ok : splitOn c (choices true as) with
  | none =>
    rw [refused ok] at made
    contradiction
  | some pair =>
    obtain ⟨a,b⟩ := pair
    obtain ⟨t,step,arm,test,first,run,goals,facts⟩ := branch calls ready ok value input made valid
    obtain ⟨source,chosen,rfl⟩ := original first
    exact ⟨(both ok).1,t,step,source,test,chosen,run,goals,facts⟩

#print axioms original
#print axioms sourceArm

#print axioms slot
#print axioms blockSlots
#print axioms armSlots
#print axioms project
end Makoto.S1.Raw.Full.Goal.Erased.Quantified
