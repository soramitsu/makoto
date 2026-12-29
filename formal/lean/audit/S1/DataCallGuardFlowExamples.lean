import DataCallGuardFlowVerify
import DataCallGuardCycles

/-! Three independent input indices. One pair must survive the
    second comparison and a nested call. The other can be rewritten
    in one arm or in the loop. A new test uses the updated index. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard.Flow
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 54000000
set_option maxRecDepth 65536

open Exchange (span wordTy dst)

inductive Edit where
  | keep | fresh | stale | side | back | wrong
  deriving BEq

def firstSwap (site : Nat) : Stmt :=
  ⟨.Call none (.Fn 0) [.Mut ⟨0,[.Index 8]⟩,.Mut ⟨0,[.Index 9]⟩] [],site,span⟩

def second (site : Nat) : Stmt :=
  ⟨.Call none (.Fn 0) [.Mut ⟨0,[.Index 9]⟩,.Mut ⟨0,[.Index 14]⟩] [],site,span⟩

def guarded (h site : Nat) (positive : Bool) (b : Block) : Stmt :=
  ⟨if positive then .If (.Copy h) b [] else .If (.Copy h) [] b,site,span⟩

def loopAt (first inner : Bool) (n : Nat) (mode : Edit) (rewriteBody : Block → Block) : Program :=
  let source := Cycles.program first n .fall
  let change : Stmt := ⟨.BoundsCheck 14 (.Copy 4) dst,17,span⟩
  let last := match mode with
    | .fresh | .wrong => [change,⟨compare 15 9 14 inner,18,span⟩,
        guarded 15 19 (if mode == .wrong then !inner else inner) [second 20,firstSwap 21]]
    | .stale => [change,second 20,firstSwap 21]
    | _ => [second 20,firstSwap 21]
  let head : Block := [⟨.Call none (.Fn 4) [] [],10,span⟩,firstSwap 11,
    ⟨.Let 12 (.Binary .Lt (.Copy 11) (.Copy 5)),12,span⟩]
  let body : Block := [second 13,⟨.Let 13 (.Binary .Add (.Copy 11) (.Copy 7)),14,span⟩,
    ⟨.Assign ⟨11,[]⟩ (.Copy 13),15,span⟩] ++ if mode == .back then [change] else []
  let arm : Block := [⟨.Let 11 (.Use (.Copy 6)),7,span⟩,
    ⟨.If (.Copy 10) (if mode == .side then [change] else []) [],8,span⟩,
    ⟨.While head (.Copy 12) [] [] (rewriteBody body) false,9,span⟩] ++ last
  let nested : Block := [⟨compare 15 9 14 inner,5,span⟩,guarded 15 6 inner arm]
  let code : Block :=
    [⟨.BoundsCheck 8 (.Copy 1) dst,0,span⟩,⟨.BoundsCheck 9 (.Copy 2) dst,1,span⟩,
     ⟨.BoundsCheck 14 (.Copy 3) dst,2,span⟩,⟨compare 10 8 9 first,3,span⟩,
     guarded 10 4 first nested,⟨.Return none,22,span⟩]
  let params : List Param := [⟨6,.Value⟩,⟨7,.Value⟩]
  let input : List LocalDecl :=
    [⟨.Source "zero" 0,wordTy,false,false,span⟩,⟨.Source "step" 0,wordTy,false,false,span⟩]
  let extra : List LocalDecl :=
    [⟨.Temp 5,wordTy,false,false,span⟩,⟨.Temp 6,.Bool,false,false,span⟩]
  {source with fns := source.fns.modify 1 fun f => {f with
    params := f.params ++ params,locals := f.locals.take 6 ++ input ++ f.locals.drop 6 ++ extra,
    body := some code}}

def exampleCore (first inner : Bool) (n : Nat) (mode : Edit) : Program :=
  loopAt first inner n mode id

def rows (p : Program) := (goals p 24).map fun qs =>
  qs.map fun (i,q) => (i,q.site,q.hyps.length,proves q)

def expected (mode : Edit) :=
  let both := match mode with
    | .back | .side => 1
    | _ => 2
  let last := if mode == .keep || mode == .fresh then 2 else 1
  [(1,some 11,both,true),(1,some 13,both,both == 2),
   (1,some 20,last,last == 2),(1,some 21,last,true)]

theorem ordered (mode : Edit) :
    rows (exampleCore true false 2 mode) = some (expected mode) := by
  cases mode <;> evaluate

theorem renewed : checkedCore (Nested.wire (exampleCore true false 2 .fresh)) 24 =
    some (exampleCore true false 2 .fresh) := by evaluate

theorem backEdge : verify (exampleCore true false 2 .back) 24 = false := by evaluate

theorem sideWrite : verify (exampleCore true false 2 .side) 24 = false := by evaluate

theorem exhausted : scan (exampleCore true false 2 .keep) 4 = none := by evaluate

#print axioms ordered
#print axioms renewed
#print axioms backEdge
#print axioms sideWrite
#print axioms exhausted
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard.Flow
