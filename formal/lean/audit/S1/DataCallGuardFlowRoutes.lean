import DataCallGuardFlowExamples

/-! Two live inequalities during a switch and a jump. The inner
    loop transfers control to its caller's header or exit. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard.Flow
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 54000000
set_option maxRecDepth 65536

open Exchange (span dst)
inductive ChangeAt where
  | clean | left | right | jump | depth
  deriving BEq

def routed (first inner : Bool) (n : Nat) (leave : Bool) (mode : ChangeAt) : Program :=
  let change : Stmt := ⟨.BoundsCheck 14 (.Copy 4) dst,27,span⟩
  let arm (where_ : ChangeAt) (k : Nat) : Block :=
    if mode == where_ then [change,second k] else [second k]
  let cases : List SwitchArm :=
    [⟨.Bool true,arm .left 23⟩,⟨.Bool false,arm .right 24⟩]
  let depth := if mode == .depth then 2 else 1
  let jump : Stmt := ⟨if leave then .Break depth else .Continue depth,26,span⟩
  let code := if mode == .jump then [change,jump] else [jump]
  loopAt first inner n .keep fun body =>
    [⟨.Switch (.Copy 15) cases,13,span⟩] ++ body.drop 1 ++
      [⟨.While [] (.Const (.Bool true)) [] [] code false,25,span⟩]

def routeRows := [11,23,24,20,21].map fun k => (1,some k,2,true)

theorem bothArms : rows (routed true false 1 true .clean) = some routeRows := by evaluate

theorem checkedContinue :
    checkedCore (Nested.wire (routed false true 1 false .clean)) 24 =
      some (routed false true 1 false .clean) := by evaluate

theorem badBreak : verify (routed true true 1 true .jump) 24 = false := by evaluate

theorem badContinue : verify (routed true true 1 false .jump) 24 = false := by evaluate

theorem badArm : verify (routed true true 1 true .right) 24 = false := by evaluate

#print axioms bothArms
#print axioms checkedContinue
#print axioms badBreak
#print axioms badContinue
#print axioms badArm
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard.Flow
