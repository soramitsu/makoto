import DataCallGuardNested

/-! The loop invokes an ordinary chain of callees in its header. Its
    switch selects one of two swaps. The next iteration and the swap
    after the loop must still have the original index comparison. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard.Cycles
open Schema Goal
open Exchange (span wordTy)
set_option autoImplicit false
set_option maxHeartbeats 36000000
set_option maxRecDepth 65536

inductive Exit where
  | fall | next | stop | leave
  deriving BEq

def nested (exit : Exit) : Block :=
  let inner := match exit with
    | .next => StmtKind.Continue 1
    | .stop => .Break 1
    | .leave => .Return none
    | .fall => .Break 0
  [⟨.While [] (.Const (.Bool true)) [] [] [⟨inner,15,span⟩] false,14,span⟩]

/-- Reserve distinct sites for the statements inside each arm. -/
def caller (positive : Bool) (arm : Block) (last : Nat) : Program :=
  let p := Series.program positive arm
  let fns := p.fns.modify 1 fun f =>
    let code := f.body.map fun b => b.dropLast ++ [⟨.Return none,last,span⟩]
    {f with body := code}
  {p with fns}

def swapAt (site : Nat) : Stmt :=
  ⟨.Call none (.Fn 0) [.Mut ⟨0,[.Index 6]⟩,.Mut ⟨0,[.Index 7]⟩] [],site,span⟩

/-- The starting counter, increment and limit are runtime arguments.
    The scanner sees the same code for zero or many iterations. -/
def program (positive : Bool) (n : Nat) (exit : Exit) : Program :=
  let head : Block :=
    [⟨.Call none (.Fn 4) [] [],6,span⟩,swapAt 7,
     ⟨.Let 10 (.Binary .Lt (.Copy 9) (.Copy 5)),8,span⟩]
  let cases : List SwitchArm :=
    [⟨.Bool true,[swapAt 10]⟩,⟨.Bool false,[swapAt 11]⟩]
  let body : Block :=
    [⟨.Switch (.Copy 8) cases,9,span⟩,
     ⟨.Let 11 (.Binary .Add (.Copy 9) (.Copy 4)),12,span⟩,
     ⟨.Assign ⟨9,[]⟩ (.Copy 11),13,span⟩] ++ nested exit
  let arm : Block :=
    [⟨.Let 9 (.Use (.Copy 3)),4,span⟩,⟨.While head (.Copy 10) [] [] body false,5,span⟩,swapAt 16]
  let branch := if positive then StmtKind.If (.Copy 8) arm [] else .If (.Copy 8) [] arm
  let code : Block :=
    [⟨.BoundsCheck 6 (.Copy 1) Exchange.dst,0,span⟩,
     ⟨.BoundsCheck 7 (.Copy 2) Exchange.dst,1,span⟩,
     ⟨.Let 8 (.Binary (if positive then .Ne else .Eq) (.Copy 6) (.Copy 7)),2,span⟩,
     ⟨branch,3,span⟩,⟨.Return none,17,span⟩]
  let f := Swap.caller .correct
  let locals : List LocalDecl :=
    f.locals.take 3 ++
    [⟨.Source "start" 0,wordTy,false,false,span⟩,⟨.Source "increment" 0,wordTy,false,false,span⟩,
     ⟨.Source "limit" 0,wordTy,false,false,span⟩,⟨.Temp 0,wordTy,false,false,span⟩,
     ⟨.Temp 1,wordTy,false,false,span⟩,⟨.Temp 2,.Bool,false,false,span⟩,
     ⟨.Source "counter" 0,wordTy,false,true,span⟩,⟨.Temp 3,.Bool,false,false,span⟩,
     ⟨.Temp 4,wordTy,false,false,span⟩]
  let params := f.params ++ [⟨3,.Value⟩,⟨4,.Value⟩,⟨5,.Value⟩]
  let main := {f with params,locals,body := some code}
  let p := Series.program positive []
  {p with fns := p.fns.set 1 main ++ Nested.functions n}

inductive Zone where
  | header | body | yes | no
  deriving BEq

def barrier (positive : Bool) (zone : Zone) (kind : StmtKind) : Program :=
  let edit : Block := [⟨kind,6,span⟩]
  let action := match zone with
    | .header => StmtKind.While edit (.Const (.Bool false)) [] [] [] false
    | .body => .While [] (.Const (.Bool true)) [] [] (edit ++ [⟨.Break 0,7,span⟩]) false
    | .yes | .no => .Switch (.Copy 5)
      [⟨.Bool true,if zone == .yes then edit else []⟩,
       ⟨.Bool false,if zone == .no then edit else []⟩]
  caller positive [Swap.call,⟨action,5,span⟩,{Swap.call with site := 8}] 9

def collision (positive : Bool) (zone : Zone) (l : Nat) : Program :=
  barrier positive zone (.Let l (.Use (.Copy (if l == 3 then 4 else 3))))

def cast (positive : Bool) (zone : Zone) : Program :=
  barrier positive zone (.Let 2 (.Cast (.Copy 3) .Usize false))

theorem accepted : checkedCore (Nested.wire (program true 2 .next)) 8 =
    some (program true 2 .next) := by evaluate

theorem prepared :
    (∀ q, Represents (Nested.wire (program true 2 .next)) q ↔
      q = program true 2 .next) ∧ Prepared (program true 2 .next) := prepareAll accepted

theorem ordered : Nested.rows (program false 2 .stop) =
    some [(1,some 7,1,true),(1,some 10,1,true),(1,some 11,1,true),(1,some 16,1,true)] := by
  evaluate

theorem refused :
    Nested.rows (collision true .header 3) = some [(1,some 4,1,true),(1,some 8,0,false)] ∧
    Nested.rows (collision false .body 4) = some [(1,some 4,1,true),(1,some 8,0,false)] ∧
    accepts Mixed.rule (cast true .no) = true ∧ verify (cast true .no) 8 = false := by
  exact ⟨by evaluate,by evaluate,by evaluate,by evaluate⟩

/-- These tests address the transfer classifier itself, independently
    of whether another checker would already reject the statement. -/
theorem destructive :
    transfers 3 4 (.Assign ⟨3,[]⟩ (.Copy 4)) = false ∧
    transfers 3 4 (.Switch (.Copy 5) [⟨.Wildcard,[]⟩,⟨.Some (some 4),[]⟩]) = false ∧
    transfers 3 4 (.While [] (.Move 6) [] [] [] false) = false := by
  exact ⟨by evaluate,by evaluate,by evaluate⟩

#print axioms accepted
#print axioms prepared
#print axioms ordered
#print axioms refused
#print axioms destructive
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard.Cycles
