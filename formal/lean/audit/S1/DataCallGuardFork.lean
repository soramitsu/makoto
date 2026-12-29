import DataCallGuardNested

/-! Both sides of a nested conditional may suspend at an ordinary call
    before or after a guarded swap. Only one route executes, but every
    route has to preserve the compared indices for use after the join. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard.Fork
open Schema Goal
open Exchange (span)
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 65536

def pause (site : Nat) : Stmt := ⟨.Call none (.Fn 4) [] [],site,span⟩

def branches (site : Nat) : Block :=
  [⟨.If (.Copy 5)
    [{Swap.call with site := site+1},pause (site+2)]
    [pause (site+3),{Swap.call with site := site+4}],site,span⟩]

def program (positive join move : Bool) (depth : Nat) : Program :=
  let flag := if move then Operand.Move 6 else .Copy 6
  let prefixCode : Block :=
    [⟨.Let 6 (.Binary .Lt (.Copy 3) (.Copy 4)),4,span⟩,
     ⟨.If flag (branches 6) (branches 11),5,span⟩]
  let tail := if join then [{Swap.call with site := 16}] else []
  let base := Series.program positive (prefixCode ++ tail)
  {base with fns := base.fns ++ Nested.functions depth}

def barrier (positive yes : Bool) (change : StmtKind) : Program :=
  let hazard : Block := [⟨change,6,span⟩]
  let choice := if yes then StmtKind.If (.Copy 5) hazard [] else .If (.Copy 5) [] hazard
  Series.program positive [Swap.call,⟨choice,5,span⟩,{Swap.call with site := 7}]

def castArm (positive yes : Bool) : Program :=
  barrier positive yes (.Let 2 (.Cast (.Copy 3) .Usize false))

def collision (positive loan yes : Bool) (l : Nat) : Program :=
  let writer := Nested.collision positive loan l
  let change : StmtKind := if loan then .Call none (.Fn 4) [.Mut ⟨l,[]⟩] []
    else .Call (some l) (.Fn 4) [] []
  let base := barrier positive yes change
  {base with fns := base.fns ++ writer.fns.drop 4}

def sites (join : Bool) : List Nat := [7,10,12,15] ++ if join then [16] else []

theorem accepted : checkedCore (Nested.wire (program true true false 2)) 8 =
    some (program true true false 2) := by evaluate

theorem prepared :
    (∀ q, Represents (Nested.wire (program true true false 2)) q ↔
      q = program true true false 2) ∧ Prepared (program true true false 2) := prepareAll accepted

theorem depth :
    verify (program false true false 2) 4 = false ∧
    verify (program false true false 2) 5 = true := by
  exact ⟨by evaluate,by evaluate⟩

theorem ordered (join : Bool) : Nested.rows (program true join false 2) =
    some ((sites join).map fun site => (1,some site,1,true)) := by
  cases join <;> evaluate

/-- Either possible write blocks the second row even when that arm
    is skipped by the concrete input. -/
theorem refused :
    Nested.rows (collision true true false 3) = some [(1,some 4,1,true),(1,some 7,0,false)] ∧
    Nested.rows (collision false false true 4) = some [(1,some 4,1,true),(1,some 7,0,false)] ∧
    accepts Mixed.rule (castArm true false) = true ∧
    verify (castArm true false) 8 = false := by
  exact ⟨by evaluate,by evaluate,by evaluate,by evaluate⟩

#print axioms accepted
#print axioms prepared
#print axioms depth
#print axioms ordered
#print axioms refused
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard.Fork
