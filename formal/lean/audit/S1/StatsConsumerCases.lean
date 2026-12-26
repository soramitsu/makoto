import StatsConsumerPackage

/-! A checked constructor, a nullary helper, two readers and a consumer
    of the whole base object. Both readers carry a real field assertion
    through a second call, then return the numeric value. -/
namespace Makoto.S1.Raw.Full.Goal.Package.Consumer.Cases
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

private def sp : Span := ⟨0,0,0⟩
private def base := Ty.Struct 0
private def refined := Ty.Refined 1
private def word := Ty.Int .U64
private def order (a : Spec) : Spec :=
  let field := fun j => (⟨.Lift ⟨.Field a j,word,sp⟩,.MathInt,sp⟩ : Spec)
  ⟨.Binary .Le (field 1) (field 0),.Bool,sp⟩
private def equal (a : Spec) (s : String) : Spec :=
  ⟨.Binary .Eq a ⟨.Int s,word,sp⟩,.Bool,sp⟩
private def temp (n : Nat) (ty : Ty) : LocalDecl := ⟨.Temp n,ty,false,false,sp⟩

private def build (x y : String) : Func :=
  let subject : Spec := ⟨.Result,refined,sp⟩
  let body : Block := [
    ⟨.Let 0 (.Struct 0 [.Const (.Int x .U64),.Const (.Int y .U64)]),1,sp⟩,
    ⟨.Let 1 (.Coerce (.Move 0)),2,sp⟩,⟨.Return (some (.Move 1)),3,sp⟩]
  let proof : Clause := ⟨order ⟨.Coerce subject,base,sp⟩,.Refinement,sp⟩
  let a := equal ⟨.Field subject 0,word,sp⟩ x
  let b := equal ⟨.Field subject 1,word,sp⟩ y
  let post : Clause := ⟨⟨.Binary .And a b,.Bool,sp⟩,.Inline,sp⟩
  ⟨⟨"demo","pair"⟩,true,false,false,false,[],[],refined,[temp 0 base,temp 1 refined],
    [],[proof,post],none,[],[],some body,none,false,sp⟩

private def helper : Func :=
  ⟨⟨"demo","unit"⟩,false,false,false,false,[],[],.Unit,[],
    [],[],none,[],[],some [⟨.Return none,0,sp⟩],none,false,sp⟩

private def caller (name : String) (operation : Rvalue) (ty : Ty) (claim : Option String) : Func :=
  let checks : Block := match claim with
    | none => []
    | some s => [⟨.Ghost (.Assert (equal ⟨.Local 2,word,sp⟩ s) .Auto),8,sp⟩]
  let code : Block := [
    ⟨.Call (some 0) (.Fn 0) [] [],4,sp⟩,
    ⟨.Let 1 (.Use (.Move 0)),5,sp⟩,
    ⟨.Let 2 operation,6,sp⟩,
    ⟨.Call none (.Fn 1) [] [],7,sp⟩] ++ checks ++ [⟨.Return (some (if ty = base then .Move 2 else .Copy 2)),9,sp⟩]
  let slot : LocalDecl := ⟨.Source "local" 0,refined,false,true,sp⟩
  ⟨⟨"demo",name⟩,true,false,false,false,[],[],ty,[temp 0 refined,slot,temp 1 ty],
    [],[],none,[],[],some code,none,false,sp⟩

private def hi := caller "hi" Read.first.op word (some "23")
private def lo := caller "lo" Read.second.op word (some "6")
private def full := caller "whole" Read.base.op base none
private def sample : Program :=
  let d : StructDef := ⟨⟨"demo","Pair"⟩,[⟨"high",word⟩,⟨"low",word⟩],false,false,none,sp⟩
  let e : RefineDef := ⟨⟨"demo","Ordered"⟩,base,order ⟨.SelfValue,base,sp⟩,sp⟩
  ⟨"demo",[],[.Struct d,.Refine e],[],[],[],[build "23" "6",helper,hi,lo,full],[],some 2⟩

@[cbv_eval] private theorem parse23 : "23".toInt? = some 23 := Int.toInt?_repr 23
@[cbv_eval] private theorem parse6 : "6".toInt? = some 6 := Int.toInt?_repr 6

private def replay : Replay Int where
  check := fun n g => decide (g.claim = .bin .eq (.int n) (.int n))
  sound := by
    intro m p n g ok ρ _ _
    rw [of_decide_eq_true ok,Term.holdsEq]

private def keys : Composed.Labels := [(some 2,.refinement),(some 3,.refinement),(some 3,.postcondition)]
private def record (k : Read) : Tag := ⟨0,4,5,6,k,keys⟩
private def rows : List (Row Int) := [.existing (.constructor keys),.existing (.ordinary []),
  .consume (record .first) [23],.consume (record .second) [6],.consume (record .base) []]

theorem accepted : Calls.accepts handed sample = true := by cbv
theorem layered' : layered sample = true := by cbv
theorem modeled : Laws.modeled sample id = true := by cbv
theorem registered : table replay Defined.derivations sample rows = true := by cbv

theorem joint : Composed.Exact sample (rows.map labelsOnly) ∧ (∃ m, Follows sample m) ∧
    ∀ m, Follows sample m → @Package.Correct m sample := by
  obtain ⟨m,eqs⟩ := Laws.existsMeaning modeled
  exact ⟨exactReturns eqs accepted registered,⟨m,eqs⟩,
    fun _ follows => Composed.package accepted layered' (covered follows registered)⟩

theorem results :
    (∃ out, Calls.enter sample 2 [] ⟨32,2⟩ 40 = .success out ∧ out.value = number 23 .U64) ∧
    (∃ out, Calls.enter sample 3 [] ⟨32,2⟩ 40 = .success out ∧ out.value = number 6 .U64) ∧
    (∃ out, Calls.enter sample 4 [] ⟨32,2⟩ 40 = .success out ∧
      out.value = .node (.record 0) [number 23 .U64,number 6 .U64]) := by
  exact ⟨⟨_,by cbv,rfl⟩,⟨_,by cbv,rfl⟩,⟨_,by cbv,rfl⟩⟩

theorem receipts :
    let check := function replay Defined.derivations sample hi
    check (.existing (.ordinary [23])) = false ∧
    check (.existing (.constructor keys)) = false ∧
    check (.consume (record .first) []) = false ∧
    check (.consume (record .first) [23,23]) = false ∧
    check (.consume (record .first) [6]) = false := by cbv

theorem inventory :
    let acceptsTag := fun t => function replay Defined.derivations sample hi (.consume t [23])
    let good := record .first
    acceptsTag (record .second) = false ∧
    acceptsTag {good with index := 1} = false ∧
    acceptsTag {good with callSite := 0} = false ∧
    acceptsTag {good with bindSite := 0} = false ∧
    acceptsTag {good with readSite := 0} = false ∧
    acceptsTag {good with keys := keys.reverse} = false := by cbv

theorem changes :
    let check := fun f => function replay Defined.derivations sample f (.consume (record .first) [23])
    check (caller "wrong" Read.first.op word (some "6")) = false ∧
    check (caller "slot" (.Load ⟨0,[.Field 0]⟩) word (some "23")) = false ∧
    check (caller "index" (.Load ⟨1,[.Field 2]⟩) word (some "23")) = false ∧
    check (caller "width" Read.first.op (.Int .U32) (some "23")) = false ∧
    (inspect sample {hi with locals := []}).isNone = true ∧
    (generate {sample with fns := [build "6" "23",helper,hi,lo,full]} hi).isNone = true := by cbv

end Makoto.S1.Raw.Full.Goal.Package.Consumer.Cases
