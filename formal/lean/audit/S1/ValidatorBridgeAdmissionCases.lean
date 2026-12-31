import ValidatorBridgeAdmissionWrites
import ValidatorBridgeAdmissionCycles
import ValidatorBridgeJoinNestedCases

/-! The controls vary scalar declarations, path joins and loop edges
    independently. The cycle example has a finite, typed inhabitant. -/
namespace Makoto.S1.ValidatorBridge.Flow.Joins.Admission.Examples
open Schema Raw Raw.Full
open Entry.Cases (stmt pkg fn)
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

def declare (j : Nat) := stmt j (.Let 1 (.Use (.Const (.Bool true))))
def finish := stmt 14 (.Return (some (.Copy 0)))
def update := stmt 2 (.Assign ⟨1,[]⟩ (.Copy 0))

def testFn (body : Block) (diverges := false) (ty : Ty := .Bool) : Func :=
  let template := fn 1 1 1
  let locals := template.locals.modify 1 fun d => {d with origin := .Source "x" 0,isMutable := true,ty}
  {template with body := some body,mayDiverge := diverges,locals}

def test (body : Block) (diverges := false) := pkg (testFn body diverges)
def zero : Spec := ⟨.Int "0",.MathInt,⟨0,0,0⟩⟩
def noMeasure := stmt 0 (.While [] (.Copy 0) [] [] [stmt 1 (.Break 0)] false)
def missing := test [noMeasure,finish]
def twice := test [declare 1,declare 2,finish]
def oneBranch := test [stmt 0 (.If (.Copy 0) [declare 1] []),declare 2,finish]
def separate := test [stmt 0 (.If (.Copy 0) [declare 1] [declare 2]),finish]
def carry := test [stmt 0 (.While [declare 1] (.Copy 0) [] [zero] [stmt 2 (.Continue 0)] false),finish]
def hidden := [stmt 4 (.While [finish] (.Copy 0) [] [zero]
  [stmt 5 (.Switch (.Copy 0) [⟨.Bool true,[]⟩,⟨.Bool false,[noMeasure]⟩])] false)]

theorem measures : Static.accepts missing = true ∧ acceptsAt missing 32 = true ∧
    accepts missing 32 = false ∧ accepts (test [noMeasure,finish] true) 32 = true ∧
    measured (testFn hidden) hidden = false ∧
    accepts (test [stmt 0 (.While [] (.Copy 0) [] [zero] [stmt 1 (.Break 0)] false),finish]) 32 = true := by
  cbv

theorem writes : Static.accepts twice = true ∧ acceptsAt twice 32 = true ∧
    accepts twice 32 = false ∧ accepts (test [declare 1,update,finish]) 32 = true := by
  cbv

theorem joins : accepts separate 32 = true ∧ acceptsAt oneBranch 32 = true ∧
    accepts oneBranch 32 = false ∧ acceptsAt carry 32 = true ∧ accepts carry 32 = false := by
  cbv

theorem nesting : accepts (Joins.Cases.examplePkg 0) 32 = true ∧
    accepts (Joins.Cases.examplePkg 0) 1 = false := by cbv

def nextField : FieldDef := ⟨"next",.Option (.Box (.Struct 0))⟩
def node : StructDef := ⟨⟨"main","Node"⟩,[nextField],false,false,none,⟨0,0,0⟩⟩
def recursiveFn := testFn [finish] false (.Struct 0)
def recursivePkg : Schema.Program := {pkg recursiveFn with types := [.Struct node]}

theorem linked : Path recursivePkg (.Struct 0) (.Struct 0) :=
  .next (.field (a := nextField) (d := node) rfl (.head _)) (.next (.option _) (.one (.box _)))

theorem allDepths (n : Nat) : Static.bounded recursivePkg n (.Struct 0) = false := cyclic linked n

theorem excluded : Static.function recursivePkg recursiveFn = false := by
  cases h : Static.function recursivePkg recursiveFn with
  | false => rfl
  | true =>
    have localType : ∃ (j : Nat) (a : LocalDecl), recursiveFn.locals[j]? = some a ∧ a.ty = .Struct 0 :=
      ⟨1,⟨.Source "x" 0,.Struct 0,false,true,⟨0,0,0⟩⟩,rfl,rfl⟩
    exact False.elim (noCycle h (.inr localType) (.inl rfl) linked)

theorem finite : Static.Has recursivePkg false (.Struct 0) (.node (.record 0) [.node .none []]) := by
  refine .record (d := node) rfl rfl ?_
  intro k x a h1 h2
  cases k with
  | zero => cases h1; cases h2; exact .none
  | succ => simp at h1

#print axioms measures
#print axioms writes
#print axioms joins
#print axioms nesting
#print axioms linked
#print axioms allDepths
#print axioms excluded
#print axioms finite
end Makoto.S1.ValidatorBridge.Flow.Joins.Admission.Examples
