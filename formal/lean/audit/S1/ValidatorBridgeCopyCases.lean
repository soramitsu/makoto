import ValidatorBridgeCopyRun

/-! The type table premises are necessary when a record is copied by
    its flag. A non-Copy container may still have a Copy field. -/
namespace Makoto.S1.ValidatorBridge.Linearity.Copy.Cases
open Schema Raw.Full Raw.Full.Static
set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 8192

private def source : Span := ⟨0,0,0⟩
private def item (t : Ty) (flag mark : Bool) : TypeDef :=
  .Struct ⟨⟨"m","Record"⟩,[⟨"x",t⟩],flag,mark,none,source⟩
private def sumOf (t : Ty) (origin : Option TypeOrigin := none) : TypeDef :=
  .Enum ⟨⟨"m","Choice"⟩,["No","Yes"],[[],[t]],origin,source⟩
private def p : Program := ⟨"p",[],[
  item .Bool true false,
  sumOf (.Struct 0),
  .Refine ⟨⟨"m","R"⟩,.Enum 1,⟨.Bool true,.Bool,source⟩,source⟩,
  item .Bool false true
  ],[],[],[],[],[],none⟩

private def flagsConflict : Program := {p with types := [item .Bool true true]}
private def badField : Program := {p with types := [item (.Option (.Struct 1)) true false,
  item .Bool false true]}

theorem basics :
    formed p = true ∧ check p (.Int .U8) = true ∧ check p (.Array (.Option (.Refined 2)) 4) = true ∧
    check p (.Struct 3) = false ∧ check p (.Slice .Bool) = false ∧ check p (.Vec .Bool) = false := by
  decide

theorem flagsNeeded :
    check flagsConflict (.Struct 0) = true ∧ Linearity.check flagsConflict (.Struct 0) = true ∧
    formed flagsConflict = false ∧ copies flagsConflict (.Struct 0) = true := by decide

theorem fieldsNeeded :
    check badField (.Struct 0) = true ∧ Linearity.check badField (.Struct 0) = true ∧
    formed badField = false ∧ copies badField (.Struct 0) = false := by decide

theorem enums :
    check {p with types := [sumOf (.Option (.Enum 0))]} (.Enum 0) = false ∧
    check {p with types := [sumOf .Bool (some .FnType)]} (.Enum 0) = false ∧
    check {p with types := [sumOf (.Box .Bool)]} (.Enum 0) = false := by decide

private def decl (t : Ty) : LocalDecl := ⟨.Temp 0,t,false,false,source⟩
private def f : Func :=
  ⟨⟨"m","f"⟩,false,false,false,false,[],[],.Unit,
    [decl (.Box (.Array (.Refined 2) 1)),decl (.Int .Usize),decl (.Struct 0)],
    [],[],none,[],[],some [],none,false,source⟩

private def choice : Place := ⟨0,[.Deref,.Index 1]⟩
private def fieldOf : Place := ⟨0,[.Deref,.Index 1,.Variant 1,.Field 0]⟩
private def flagOf : Place := ⟨0,[.Deref,.Index 1,.Variant 1,.Field 0,.Field 0]⟩

private def state : St :=
  {whole := [true,true,true], maybe := [true,true,true], facts := [(choice,1)]
   index := [(.Index 1,⟨0,[.Deref]⟩,some 1)]}

theorem operands : (operand p f state (.Copy 0)).isSome = false ∧
    (operand p f state (.Copy 1)).isSome = true ∧ (operand p f state (.Copy 2)).isSome = true := by
  decide

theorem loads :
    (rvalue p f state .Bool (.Load flagOf)).isSome = true ∧
    (rvalue p f state (.Struct 0) (.Load fieldOf)).isSome = true ∧
    (rvalue p f {state with facts := []} .Bool (.Load flagOf)).isSome = false ∧
    (rvalue p f {state with index := []} .Bool (.Load flagOf)).isSome = false := by decide

private def data : Value := .node (.record 0) [bit true]
private def stored : Store :=
  {locals := [.node (.box 7) [.node .array [.node (.variant 1 1) [data]]],number 0 .Usize,data]
   tickets := [⟨0,[0],1,1,0⟩]}

theorem values :
    readOperand stored (.Copy 2) = some (data,stored) ∧
    compute stored (.Load flagOf) = .ok (bit true,stored) ∧
    compute stored (.Load fieldOf) = .ok (data,stored) ∧
    load {stored with tickets := []} flagOf = none := by cbv

theorem multiplicity :
    let owned := Ty.Box (.Array (.Refined 2) 1)
    (rvalue p f state (.Array owned 0) (.Repeat (.Move 0) 0)).isSome = false ∧
    (rvalue p f state (.Array owned 1) (.Repeat (.Move 0) 1)).isSome = true ∧
    (rvalue p f state (.Array owned 2) (.Repeat (.Move 0) 2)).isSome = false ∧
    (rvalue p f state (.Array (.Struct 0) 2) (.Repeat (.Copy 2) 2)).isSome = true := by decide

#print axioms flagsNeeded
#print axioms values
end Makoto.S1.ValidatorBridge.Linearity.Copy.Cases
