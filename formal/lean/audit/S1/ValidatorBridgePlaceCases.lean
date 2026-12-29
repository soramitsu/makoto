import ValidatorBridgePlaceStore

/-! NP-06 controls. Same-element writes through two different index
    locals can change a variant or a vector length. These checks include
    concrete Raw execution and the projection comparisons. -/
namespace Makoto.S1.ValidatorBridge.Paths.Cases
open Schema Raw.Full Raw.Full.Static
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

private def root : Place := ⟨0,[]⟩
private def atOne : Place := ⟨0,[.Index 1]⟩
private def atTwo : Place := ⟨0,[.Index 2]⟩
private def byRange : Place := ⟨0,[.Range 1 3]⟩
private def inner : Place := ⟨0,[.Index 2,.Variant 1,.Field 0]⟩
private def field (i : Nat) : Place := ⟨0,[.Index 1,.Variant 1,.Field i]⟩
private def singleton (x : Value) : Store :=
  {locals := [.node .array [x],number 0 .Usize,number 0 .Usize,number 1 .Usize]
   tickets := [⟨0,[],1,1,0⟩,⟨0,[],2,1,0⟩,⟨0,[],3,1,1⟩]}

private def absent := Value.node .none []
private def present := Value.node .some [bit true]
private def lengthZero := Value.node (.vec none 0) []
private def lengthOne := Value.node (.vec (some 17) 1) [bit true]

theorem spelling : atOne.proj ≠ atTwo.proj ∧ mayContain atOne atTwo = true ∧
    retained atOne atTwo false = false := by decide

theorem changedTag :
    (load (singleton absent) atTwo).bind tagOf = some 0 ∧
    ((assign (singleton absent) atOne present).bind (fun t => load t atTwo)).bind tagOf = some 1 := by
  cbv

theorem changedLength :
    (load (singleton lengthZero) atTwo).map (fun v => v.children.length) = some 0 ∧
    ((assign (singleton lengthZero) atOne lengthOne).bind (fun t => load t atTwo)).map
      (fun v => v.children.length) = some 1 := by cbv

theorem range :
    mayContain byRange atTwo = true ∧ retained byRange atTwo true = false ∧
    retained root root true = true ∧ retained root atTwo true = false := by decide

theorem payload :
    mayContain atOne inner = true ∧ relation (field 0) (field 1) = .disjoint ∧
    retained (field 0) (field 1) false = true := by decide

theorem firstMismatch :
    relation (field 1) inner = .dynamic ∧ mayContain (field 1) inner = false := by decide

theorem together : relation atOne atOne = .nested ∧ relation atOne inner = .dynamic ∧
    relation atOne byRange = .dynamic := by decide

theorem endpoints : mentionsIndex byRange 1 = true ∧ mentionsIndex byRange 3 = true ∧
    mentionsIndex byRange 2 = false := by decide

private def dropped : St :=
  {whole := [true,true,true,true], maybe := [true,true,true,true], holes := [(atOne,true)]}

theorem hole : ready dropped atTwo = false ∧ reaches dropped atTwo = true ∧
    reaches dropped inner = false := by decide

private def observed : St :=
  {dropped with
    holes := []
    facts := [(atTwo,0)]
    index := [(.Index 3,atTwo,none),(.Index 1,root,some 1)]}

theorem removed :
    (refresh observed observed atOne false).facts = [] ∧
    (refresh observed observed atOne false).index = [(.Index 1,root,some 1)] := by cbv

private def localDecl (t : Ty) : LocalDecl := ⟨.Temp 0,t,false,true,⟨0,0,0⟩⟩
private def function : Func :=
  ⟨⟨"m","f"⟩,false,false,false,false,[],[],.Unit,
    [localDecl (.Array .Bool 1),localDecl (.Int .Usize),localDecl (.Int .Usize),localDecl (.Int .Usize)],
    [],[],none,[],[],some [],none,false,⟨0,0,0⟩⟩
private def program : Schema.Program := ⟨"p",[],[],[],[],[],[function],[],none⟩
private def state : St := {dropped with holes := [],index := [(.Index 1,root,some 1)]}
private def operand : Operand := .Const (.Bool true)

theorem writable : (Paths.check program function state atOne operand).isSome = true := by cbv

theorem performed :
    perform function (singleton (bit false)) (.Assign atOne operand) = .ok {data := singleton (bit true)} := by
  cbv

theorem unchecked :
    (Paths.check program function state atTwo operand).isSome = false := by cbv

theorem wrongType :
    (Paths.check program function state atOne (.Const .Unit)).isSome = false := by cbv

#print axioms spelling
#print axioms changedTag
#print axioms changedLength
#print axioms removed
#print axioms performed
end Makoto.S1.ValidatorBridge.Paths.Cases
