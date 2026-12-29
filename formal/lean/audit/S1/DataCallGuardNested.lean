import DataCallGuardSeries

/-! The second swap needs its own row after an ordinary call. A cast
    in the resumed block stops propagation. A callee that overwrites a
    compared slot can make the second swap alias its own argument. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard.Nested
open Schema Goal
open Exchange (span wordTy)
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 65536

def functions (n : Nat) : List Func :=
  (List.range n).map fun i =>
    let child : Block := if i+1 < n then [⟨.Call none (.Fn (5+i)) [] [],0,span⟩] else []
    ⟨⟨"sample",s!"noop{i}"⟩,true,false,false,false,[],[],.Unit,[],[],[],none,[],[],
      some (child ++ [⟨.Return none,child.length,span⟩]),none,false,span⟩

def program (positive : Bool) (n : Nat) (cast : Bool) : Program :=
  let arm := Series.between 4 none []
  let code := if cast then
      arm.take 2 ++ [⟨.Let 2 (.Cast (.Copy 3) .Usize false),6,span⟩,{Swap.call with site := 7}]
    else arm
  let base := Series.program positive code
  {base with fns := base.fns ++ functions n}

def wire (p : Program) : List UInt8 :=
  match Windows.CoreBytes.encode 256 (Schema.encode p) with
  | some (len,xs) => Cert.Steps.unpack len xs
  | none => []

/-- Either store the result in the compared slot or lend that slot
    mutably. On input (0,2) both versions leave the indices equal. -/
def collision (positive loan : Bool) (l : Nat) : Program :=
  let value := Operand.Const (.Int (if l == 3 then "2" else "0") .Usize)
  let writer : Func := if loan then
    ⟨⟨"sample","replace"⟩,true,false,false,false,[],[⟨0,.RefMut⟩],.Unit,
      [⟨.Source "x" 0,wordTy,false,false,span⟩],[],[],none,[],[],
      some [⟨.Assign ⟨0,[]⟩ value,0,span⟩,⟨.Return none,1,span⟩],none,false,span⟩
    else
    ⟨⟨"sample","replace"⟩,true,false,false,false,[],[],wordTy,[],[],[],none,[],[],
      some [⟨.Return (some value),0,span⟩],none,false,span⟩
  let arm := if loan then Series.between 4 none [.Mut ⟨l,[]⟩] else Series.between 4 (some l) []
  let base := Series.program positive arm
  {base with fns := base.fns ++ [writer]}

def rows (p : Program) := (goals p 8).map fun qs =>
  qs.map fun (i,q) => (i,q.site,q.hyps.length,proves q)

theorem accepted :
    checkedCore (wire (program false 2 false)) 8 = some (program false 2 false) := by evaluate

theorem prepared :
    (∀ q, Represents (wire (program false 2 false)) q ↔ q = program false 2 false) ∧
    Prepared (program false 2 false) := prepareAll accepted

theorem exactRows :
    rows (program false 2 false) = some [(1,some 4,1,true),(1,some 6,1,true)] ∧
    rows (program false 2 true) = some [(1,some 4,1,true),(1,some 7,0,false)] ∧
    rows (collision true true 3) = some [(1,some 4,1,true),(1,some 6,0,false)] ∧
    rows (collision false false 4) = some [(1,some 4,1,true),(1,some 6,0,false)] := by
  exact ⟨by evaluate,by evaluate,by evaluate,by evaluate⟩

#print axioms accepted
#print axioms prepared
#print axioms exactRows
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard.Nested
