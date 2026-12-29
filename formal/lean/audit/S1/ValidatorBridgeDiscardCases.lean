import ValidatorBridgeDiscard

/-! Controls for the direct, wrapped and inactive cases of E0925.
    The two self references exercise the traversal independently of
    the separate formation check. -/
namespace Makoto.S1.ValidatorBridge.Linearity.Cases
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

private def atZero : Span := ⟨0,0,0⟩
private def field (name : String) (t : Ty) : FieldDef := ⟨name,t⟩
private def structureOf (name : String) (fs : List FieldDef) (mark : Bool) : TypeDef :=
  .Struct ⟨⟨"m",name⟩,fs,false,mark,none,atZero⟩

private def program : Program := ⟨"p",[],[
  structureOf "Token" [] true,
  .Enum ⟨⟨"m","Choice"⟩,["No","Yes"],[[],[.Bool,.Box (.Struct 0)]],none,atZero⟩,
  .Refine ⟨⟨"m","R"⟩,.Enum 1,⟨.Bool true,.Bool,atZero⟩,atZero⟩,
  structureOf "Tree" [field "tail" (.Vec (.Struct 3))] false,
  structureOf "Pair" [field "tail" (.Vec (.Struct 4)),field "head" (.Refined 2)] false
  ],[],[],[],[],[],none⟩

private def param (t : Ty) : LocalDecl := ⟨.Source "x" 0,t,false,false,atZero⟩
private def fn (i : Intrinsic) (t : Ty) (r : Ty) : Func :=
  ⟨⟨"m","f"⟩,true,false,false,false,[],[⟨0,.Value⟩],r,[param t],[],[],none,[],[],none,
    some i,false,atZero⟩

private def cut (t : Ty) : Func :=
  {fn (.Heap .VecTruncate) (.Vec t) .Unit with
    params := [⟨0,.RefMut⟩,⟨1,.Value⟩]
    locals := [param (.Vec t),param (.Int .Usize)]}

private def declarations (t : Ty) : List Func :=
  [cut t,fn (.Heap .BoxTryNew) t (.Option (.Box t)),
    fn (.Heap .SharedTryNew) t (.Option (.Shared t)),fn (.Sync .TaskDetach) (.Task t) .Unit]

private def allAt (t : Ty) (b : Bool) : Bool :=
  (declarations t).all fun g => payload g == some t && admits program g == b

theorem direct : allAt (.Struct 0) false = true := by decide
theorem nested : allAt (.Option (.Box (.Struct 0))) false = true := by decide
theorem task : allAt (.Task .Unit) false = true := by decide
theorem scalar : allAt (.Int .U8) true = true := by decide
theorem owner : allAt (.Box .Bool) true = true := by decide
theorem inactive : allAt (.Refined 2) false = true := by decide
theorem cycle : check program (.Struct 3) = false ∧ check program (.Struct 4) = true := by decide
theorem handles :
    check program (.Slice (.Array (.Shared (.Mutex (.Option (.Struct 0)))) 0)) = true ∧
    check program (.Atomic (.Task .Bool)) = true := by decide

theorem missing : payload (fn (.Heap .BoxTryNew) .Bool (.Option (.Box .Unit))) = none ∧
    payload {cut .Bool with params := [⟨0,.Ref⟩,⟨1,.Value⟩]} = none := by decide

private def nestedBoxes : Nat → Ty
  | 0 => .Struct 0
  | n+1 => .Box (nestedBoxes n)

theorem boundary : check program (nestedBoxes 64) = true ∧
    Static.bounded program 64 (nestedBoxes 64) = false ∧
    Static.linear program 64 (nestedBoxes 64) = false := by decide

theorem native : Calls.native program (cut (.Box .Bool)) = true ∧
    Calls.native program (cut (.Option (.Box (.Struct 0)))) = false := by decide

private def element : Value := .node (.box 7) [bit false]

theorem carriedOwners :
    Calls.operate .VecTruncate [.node (.vec (some 1) 1) [element],number 0 .Usize] =
    some ([.node (.vec (some 1) 1) [],number 0 .Usize],[7],unit) := by cbv

theorem noLinear : element.every (unmarked program) = true ∧
    (Value.node (.box 8) [.node (.record 0) []]).every (unmarked program) = false := by cbv

#print axioms direct
#print axioms cycle
#print axioms boundary
#print axioms native
end Makoto.S1.ValidatorBridge.Linearity.Cases
