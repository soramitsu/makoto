import ValidatorBridgeJoinSafe
import ValidatorBridgeJoinBranchCases

/-! A live loop with an If and an exhaustive Boolean switch.
    The true argument takes a continue after a write. The false
    argument takes a break. Both reach a common return. -/
namespace Makoto.S1.ValidatorBridge.Flow.Joins
open Schema Raw Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

namespace Cases
open Entry.Cases

def rank : Spec :=
  let span : Span := ⟨0,0,0⟩
  let flag : Spec := ⟨.Local 1,.Bool,span⟩
  let n := fun i => Spec.mk (.Int i) .MathInt span
  ⟨.If flag (n "1") (n "0"),.MathInt,span⟩

def code (edit : Nat) : Block :=
  let init := stmt 0 (.Let 1 (.Use (.Const (.Bool true))))
  let read := if edit == 1 then 2 else 0
  let write := stmt 4 (.Assign ⟨1,[]⟩ (.Const (.Bool false)))
  let other := stmt 5 (.Assign ⟨1,[]⟩ (.Copy (if edit == 5 then 2 else 0)))
  let arms : List SwitchArm :=
    [⟨.Bool true,[write]⟩,⟨.Bool (edit == 3),[other]⟩]
  let choose := stmt 3 (.Switch (.Copy 0) arms)
  let again := stmt 7 (.Continue (if edit == 2 then 1 else 0))
  let stop := stmt 8 (.Break (if edit == 4 then 1 else 0))
  let body := [stmt 2 (.If (.Copy 0) [choose] []),stmt 6 (.If (.Copy 0) [again] [stop])]
  [init,stmt 1 (.While [] (.Copy 1) [] [rank] body false),stmt 9 (.Return (some (.Copy read)))]

def exampleFn (edit : Nat) : Func :=
  let template := fn 1 1 1
  let locals := template.locals.modify 1 (fun d => {d with origin := .Source "active" 0,isMutable := true})
  {template with body := some (code edit),locals}

def examplePkg (edit : Nat) : Schema.Program := pkg (exampleFn edit)

def verified (edit : Nat) := acceptsAt (examplePkg edit) 32

def malformed : Static.St := ⟨[true],[true],[(⟨0,[]⟩,false),(⟨0,[]⟩,true)],[],[]⟩

def marked : Static.St := ⟨[true],[true],[(⟨0,[]⟩,true)],[],[]⟩

def unchecked : Static.St := ⟨[true],[true],[],[],[(.Field 0,⟨0,[]⟩,none)]⟩

theorem rejected : (pair malformed marked).isNone = true ∧
    (pair unchecked marked).isNone = true ∧ (pair marked marked).isSome = true := by cbv

theorem divergence :
    ((Entry.record malformed).merge (Entry.record marked)).view.holes ≠
      (Static.merge malformed marked).holes := by cbv; simp

theorem nested : verified 0 = true := by cbv

theorem controls : verified 1 = false ∧ verified 2 = false ∧ verified 3 = false ∧
    verified 4 = false ∧ verified 5 = false ∧ acceptsAt (examplePkg 0) 2 = false := by cbv

#print axioms rejected
#print axioms divergence
#print axioms nested
#print axioms controls
end Cases
end Makoto.S1.ValidatorBridge.Flow.Joins
