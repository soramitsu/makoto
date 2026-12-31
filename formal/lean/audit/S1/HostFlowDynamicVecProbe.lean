import HostFlowDynamicVecSource
import HeapRecords

/-! Construct and decode a Core sample with two vector routines.
    Each reserves before and after moving to another local. One returns
    that vector and the other releases it and returns the reserve flag. -/
open Makoto.S1 Schema Raw Full HostLive StaticFlow Dynamic.Declared.Split.Plan
open CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows
set_option autoImplicit false
set_option maxRecDepth 8192

private def failureAt {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private def span : Schema.Span := ⟨0,0,0⟩
private def word : Schema.Ty := .Int .I64
private def vec : Schema.Ty := .Vec word
private def arg : Schema.Ty := .Int .Usize

private def lengthCheck (test : SpecBinOp) (text : String) (wrong : Bool := false) : Clause :=
  let result : Schema.Spec := ⟨.Result,if wrong then .Vec .Bool else vec,span⟩
  let view : Schema.Spec := ⟨.View result,.Seq word,span⟩
  let size : Schema.Spec := ⟨.SeqLen view,.MathInt,span⟩
  ⟨⟨.Binary test size ⟨.Int text,.MathInt,span⟩,.Bool,span⟩,.Inline,span⟩

private def limit (test : SpecBinOp) : Clause :=
  let x : Schema.Spec := ⟨.Lift ⟨.Local 0,arg,span⟩,.MathInt,span⟩
  ⟨⟨.Binary test x ⟨.Int "0",.MathInt,span⟩,.Bool,span⟩,.Inline,span⟩

private def routine (release : Bool) (edit : Nat) : Func :=
  let types : List Schema.Ty := [arg,arg,vec,.Bool,vec,.Bool,vec]
  let locals := types.zipIdx.map fun x =>
    LocalDecl.mk (.Temp x.2) x.1 false (x.2 == 2 || x.2 == 4) span
  let maker := if edit == 6 then 2 else 0
  let slot := if edit == 7 then 2 else 4
  let ghost := if edit == 8 then [(limit .Ge).prop] else []
  let drop := Stmt.mk (.Drop ⟨4,[]⟩) 5 span
  let finish : Schema.Operand := if release then .Copy 5 else .Move (if edit == 9 then 2 else 4)
  let code : Block :=
    [⟨.Call (some 6) (.Fn maker) [] ghost,0,span⟩,
     ⟨.Let 2 (.Use (.Move 6)),1,span⟩,
     ⟨HostReserve.kind 3 1 2 (.Copy 0),2,span⟩,
     ⟨.Let 4 (.Use (.Move 2)),3,span⟩,
     ⟨HostReserve.kind 5 1 slot (.Copy 1),4,span⟩] ++
    (if release || edit == 10 then [drop] else []) ++
    (if edit == 11 then [⟨.Ghost (.Assume (limit .Ge).prop),7,span⟩] else []) ++
    [⟨.Return (some finish),6,span⟩]
  let pre := if release && edit != 4 then [limit .Gt] else []
  let post := if release then [limit (if edit == 3 then .Lt else .Gt)] else
    [lengthCheck .Eq (if edit == 1 then "1" else "0") (edit == 12),
     if edit == 13 then limit .Ge else lengthCheck (if edit == 2 then .Lt else .Le) "0"]
  ⟨⟨"vec",if release then "try" else "empty"⟩,true,false,false,false,[],
    [⟨0,.Value⟩,⟨1,.Value⟩],if release then .Bool else vec,locals,pre,post,
    none,[],(if edit == 5 then [] else [.Alloc]),some code,none,false,span⟩

private def program (make reserve : Func) (edit : Nat) : Schema.Program :=
  let called := if edit == 14 then {reserve with requires := [limit .Ge]} else reserve
  ⟨"vec",["src/main.mkt"],[],[],[],[],
    [make,called,routine false edit,routine true edit],[],some 2⟩

private def bytes (p : Schema.Program) : IO (List UInt8) := do
  let some (n,w) := Windows.CoreBytes.encode 512 (Schema.encode p) | failureAt "encoding"
  return (List.range n).map fun j => (w >>> (8*j)).toUInt8

namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.VecAudit.CheckedExample
open Raw.Full.Goal HostReserve.StaticVec

/-- Independently check both original clauses and refute the changed equality.
    No result annotation has been changed here. -/
theorem contract [Meaning] (p : Schema.Program) (args : List Full.Value)
    (s : Store) {v : Full.Value} (out : Elements.OnlyStorage v) :
    Promises p (routine false 0) args s v ∧ ¬Promises p (routine false 1) args s v := by
  have zero : "0".toInt? = some 0 := Int.toInt?_repr 0
  have one : "1".toInt? = some 1 := Int.toInt?_repr 1
  have math : isBool p .MathInt = false := rfl
  obtain ⟨_,_,rfl⟩ := out
  constructor
  · intro c mem
    have inside : c ∈ [lengthCheck .Eq "0",lengthCheck .Le "0"] := mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at inside
    rcases inside with rfl|rfl <;>
      simp [lengthCheck,mean,meanBinary,Image.yes,math,image,Goal.label,Image.children,
        Image.num,intOp,compared,zero]
  intro h
  have bad := h (lengthCheck .Eq "1") (by exact List.mem_cons_self)
  simp [lengthCheck,mean,meanBinary,Image.yes,math,image,Goal.label,Image.children,
    Image.int,Image.bool,one] at bad

end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan.VecAudit.CheckedExample

private def obs : HostBox.Obs := fun _ _ => []
private def input (fid steps : Nat) (x y : Int) (a b : Bool) : HostBox.Request obs :=
  ⟨fid,[number x .Usize,number y .Usize],⟨steps,1⟩,steps,
    (fun i => if i == 0 then a else b),0,
    (fun _ r => Host.fallback obs r.call r.initial),Effects.World.finite [],Calls.noInput⟩

private def exercise (bs : List UInt8) (release a b : Bool) (y : Nat) : IO Unit := do
  let steps := if release then 7 else 6
  let req := input (if release then 3 else 2) steps 5 y a b
  let .success out := HostReserve.entry bs req | failureAt "execution"
  let id := if b then some (if a then 2 else 1) else if a then some 1 else none
  let cap := if b then (if a then max 10 y else y) else if a then 5 else 0
  let result := if release then bit b else Full.Value.node (.vec id cap) []
  let retired := (if release then id.toList else []) ++ (if a && b then [1] else [])
  unless out.value == result && out.memory.host.calls.live.store.retired == retired &&
      out.state.ticks == steps && out.history.length == steps && out.memory.next == 2 do
    failureAt s!"result, retired storage or cost {release} {a} {b} {y}"
  for cut in [{req with budget := ⟨steps-1,1⟩},{req with fuel := steps-1}] do
    let .rejected .limit .. := HostReserve.entry bs cut | failureAt "missed limit"

def main : IO Unit := do
  let some make := Heap.Contracts.record word "i64" .VecNew | failureAt "maker"
  let some reserve := Heap.Contracts.record word "i64" .VecTryReserve | failureAt "reserve"
  let bs ← bytes (program make reserve 0)
  let some (p,a) := VecAudit.verify bs 8 1 | failureAt "unverified audit"
  let rows := a.logical.functions.map fun r => (r.1,r.2.length)
  unless rows == [(2,2),(3,1)] && (Discharged.published a.logical).length == 3 &&
      (Discharged.extra a.logical).isEmpty do failureAt "missing body or goal"
  if (generate p).isSome || (Generated.Automatic.check bs 8 1).isSome ||
      (HeapAudit.check bs 8 1).isSome || (HostReserve.StaticVec.Line.verify bs).isSome then
    failureAt "expected additional case"
  for release in [false,true] do
    for a in [false,true] do
      for b in [false,true] do
        for y in [7,23] do exercise bs release a b y
  let .success out := HostReserve.entry bs (input 2 6 0 18446744073709551615 true true)
    | failureAt "zero or overflow"
  unless out.value == .node (.vec none 0) [] && out.memory.next == 0 do
    failureAt "charged a no-op or an impossible reservation"
  for edit in [1,2,3,4] do
    let changed ← bytes (program make reserve edit)
    let some (_,t) := VecAudit.check changed 8 1 | failureAt s!"failed to generate {edit}"
    let proved := (Discharged.published t.logical).map HeapAudit.discharge
    let expected := [true,true,true].set (min 2 (edit-1)) false
    unless proved == expected && (VecAudit.verify changed 8 1).isNone do
      failureAt s!"missed invalid claim {edit}"
  for edit in [5,6,7,8,9,10,11,12,13,14] do
    let changed ← bytes (program make reserve edit)
    unless (Raw.decodeAll changed).isSome do failureAt s!"undecodable edit {edit}"
    if (VecAudit.check changed 8 1).isSome then failureAt s!"unsupported call or clause {edit}"
  for changed in [bs.dropLast,bs ++ [10]] do
    if (VecAudit.check changed 8 1).isSome then failureAt "byte edit"
  IO.println "Two checked bodies, three discharged postconditions, seventeen returns and thirty-two limits."
  IO.println "Four unverified claim sets, ten unsupported edits and two byte edits."
