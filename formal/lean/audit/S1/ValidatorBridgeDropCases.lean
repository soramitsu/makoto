import ValidatorBridgeDrop

/-! Moving a linear value is a separate rule. Explicit drops must
    reject it even when it is nested or in a currently inactive arm. -/
namespace Makoto.S1.ValidatorBridge.Linearity.Drops.Cases
open Schema Raw.Full Raw.Full.Static
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192

private def source : Span := ⟨0,0,0⟩
private def p : Program := ⟨"p",[],[
  .Struct ⟨⟨"m","T"⟩,[],false,true,none,source⟩,
  .Enum ⟨⟨"m","E"⟩,["None","Some"],[[],[.Box (.Struct 0)]],none,source⟩,
  .Refine ⟨⟨"m","R"⟩,.Enum 1,⟨.Bool true,.Bool,source⟩,source⟩
  ],[],[],[],[],[],none⟩

private def decl (t : Ty) : LocalDecl := ⟨.Temp 0,t,false,false,source⟩

private def f (t : Ty) : Func :=
  ⟨⟨"m","f"⟩,false,false,false,false,[],[],.Unit,
    [decl t,decl (.Int .Usize),decl (.Int .Usize)],[],[],none,[],[],some [],none,false,source⟩

private def baseSlot : Place := ⟨0,[]⟩
private def atIndex : Place := ⟨0,[.Index 1]⟩
private def spanOf : Place := ⟨0,[.Range 1 2]⟩
private def state : St :=
  {whole := [true,true,true], maybe := [true,true,true], facts := [(baseSlot,1)]
   index := [(.Index 1,baseSlot,none),(.Range 1 2,baseSlot,none)]}

private def dropOk (t : Ty) (q : Place) : Bool := (atomic p (f t) state (.Drop q)).isSome

theorem root : dropOk (.Box .Bool) baseSlot = true ∧
    dropOk (.Option (.Box (.Struct 0))) baseSlot = false := by decide

theorem range : dropOk (.Vec (.Box .Bool)) spanOf = true ∧
    dropOk (.Vec (.Struct 0)) spanOf = false ∧
    dropOk (.Vec (.Box .Bool)) ⟨0,[.Range 2 1]⟩ = false := by decide

theorem index : dropOk (.Vec (.Box .Bool)) atIndex = true ∧
    dropOk (.Vec (.Struct 0)) atIndex = false ∧
    dropOk (.Vec (.Box .Bool)) ⟨0,[.Index 2]⟩ = false := by decide

theorem variant : dropOk (.Refined 2) ⟨0,[.Variant 1,.Field 0]⟩ = false ∧
    dropOk (.Option (.Box .Bool)) ⟨0,[.Variant 1,.Field 0]⟩ = true ∧
    dropOk (.Refined 2) baseSlot = false := by decide

theorem dereference : dropOk (.Box (.Box .Bool)) ⟨0,[.Deref]⟩ = true ∧
    dropOk (.Box (.Struct 0)) ⟨0,[.Deref]⟩ = false := by decide

private def stored : Store :=
  {locals := [.node (.vec (some 4) 2) [.node (.box 6) [bit false],.node (.box 8) [bit true]],
    number 0 .Usize,number 1 .Usize]
   tickets := [⟨0,[],1,2,0⟩,⟨0,[],2,2,1⟩]
   retired := [2]}

theorem exactOwners :
    (dropAt stored spanOf).map (·.retired) = some [6,2] ∧
    (dropAt stored baseSlot).map (·.retired) = some [4,6,8,2] ∧
    (dropAt stored atIndex).map (·.retired) = some [6,2] := by cbv

#print axioms range
#print axioms exactOwners
end Makoto.S1.ValidatorBridge.Linearity.Drops.Cases
