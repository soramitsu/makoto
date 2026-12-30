import HostFlowDynamicPushSource

/-! Two attempts to grow a fresh vector. The second follows an actual
    push and may have to move its element. A refused second reservation
    must preserve the first parameter in the result. -/
open Makoto.S1 Schema Raw Full HostReserve.VC
set_option autoImplicit false
set_option maxRecDepth 8192

private def failCase {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private def span : Schema.Span := ⟨0,0,0⟩
private def vec : Schema.Ty := .Vec .Bool
private def seen : Schema.Spec := ⟨.View ⟨.Result,vec,span⟩,.Seq .Bool,span⟩
private def arg (i : Nat) : Schema.Spec := ⟨.Local i,.Bool,span⟩
private def choiceOf (a b : Schema.Spec) : Schema.Spec := ⟨.Binary .Or a b,.Bool,span⟩
private def equal (xs : List Schema.Spec) : Schema.Spec :=
  let rhs : Schema.Spec := if xs.isEmpty then ⟨.SeqEmpty,.Seq .Bool,span⟩
    else ⟨.SeqLit xs,.Seq .Bool,span⟩
  ⟨.Binary .Eq seen rhs,.Bool,span⟩

private def outputs (edit : Nat) : Clause :=
  let denied := equal []
  let one := equal [arg 0]
  let two := if edit == 4 then equal [arg 1,arg 0] else equal [arg 0,arg 1]
  let a := if edit == 1 then one else denied
  let b := if edit == 2 then denied else one
  let c := if edit == 3 then one else if edit == 9 then ⟨.Bool true,.Bool,span⟩ else two
  ⟨choiceOf a (choiceOf b c),.Inline,span⟩

private def maximum (n : String) : Clause :=
  let size : Schema.Spec := ⟨.SeqLen seen,.MathInt,span⟩
  ⟨⟨.Binary .Le size ⟨.Int n,.MathInt,span⟩,.Bool,span⟩,.Inline,span⟩

private def push (i site : Nat) : Stmt :=
  ⟨.Call none (.Fn 2) [.Mut ⟨3,[]⟩,.Value (.Copy i)] [],site,span⟩

private def reserve (dst site : Nat) : Stmt :=
  ⟨HostReserve.kind dst 1 3 (.Const (.Int "1" .Usize)),site,span⟩

private def routine (edit : Nat) : Func :=
  let types : List Schema.Ty := [.Bool,.Bool,vec,vec,.Bool,.Bool]
  let locals := types.zipIdx.map fun x => LocalDecl.mk (.Temp x.2) x.1 false (x.2 == 3) span
  let denied := if edit == 6 then [push 0 8] else []
  let ok : Block := [push 0 4] ++
    (if edit == 7 then [push 1 9] else []) ++
    [reserve 5 5,⟨.If (.Copy 5) [push (if edit == 12 then 0 else 1) 7] [],6,span⟩]
  let code : Block :=
    [⟨.Call (some 2) (.Fn 0) [] [],0,span⟩,
     ⟨.Let 3 (.Use (.Move 2)),1,span⟩,reserve 4 2,⟨.If (.Copy 4) ok denied,3,span⟩] ++
    (if edit == 10 then [⟨.Ghost (.Assume (outputs 0).prop),10,span⟩] else []) ++
    [⟨.Return (some (.Move 3)),11,span⟩]
  ⟨⟨"push","twice"⟩,true,false,false,false,[],[⟨0,.Value⟩,⟨1,.Value⟩],vec,locals,[],
    [outputs edit,maximum (if edit == 5 then "1" else "2")],none,[],
    (if edit == 11 then [] else [.Alloc]),some code,none,false,span⟩

private def program (ops : List Func) (edit : Nat) : Schema.Program :=
  let ops := if edit == 8 then ops.modify 2 (fun g => {g with requires := []}) else ops
  ⟨"push",["src/main.mkt"],[],[],[],[],ops ++ [routine edit],[],some 3⟩

private def bytes (p : Schema.Program) : IO (List UInt8) := do
  let some (n,w) := Windows.CoreBytes.encode 512 (Schema.encode p) | failCase "encoding"
  return (List.range n).map fun j => (w >>> (8*j)).toUInt8

private def obs : HostBox.Obs := fun _ _ => []
private def input (x y a b : Bool) : HostBox.Request obs :=
  ⟨3,[bit x,bit y],⟨20,1⟩,20,(fun i => if i == 0 then a else b),0,
    (fun _ r => Host.fallback obs r.call r.initial),Effects.World.finite [],Calls.noInput⟩

namespace Makoto.S1.HostReserve.VC.PushAudit.CheckedExample
open Raw.Full.Goal

/-- Independently establish the sequence and length clauses from the
    three possible source results, retaining the order of both inputs. -/
theorem choices [Meaning] (p : Schema.Program) (x y : Bool) (s : Store)
    {xs : List Full.Value} (id : Option Nat) (cap : Nat)
    (one : xs = [] ∨ xs = [bit x] ∨ xs = [bit x,bit y]) :
    Promises p (routine 0) [bit x,bit y] s (.node (.vec id cap) xs) := by
  have noLoans : ∀ q ∈ (routine 0).params, q.mode ≠ .RefMut := by simp [routine]
  have parsed : "2".toInt? = some 2 := Int.toInt?_repr 2
  have seq : isBool p (.Seq .Bool) = false := rfl
  unfold Promises Goal.Post
  rw [finalsPlain noLoans]
  intro c mem
  have cases : c ∈ [outputs 0,maximum "2"] := mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with rfl|rfl
  · rcases one with rfl|rfl|rfl <;>
      simp [outputs,choiceOf,equal,seen,arg,mean,means,meanBinary,seq,image,Goal.label,
        Goal.inputs,Image.yes]
  rcases one with rfl|rfl|rfl <;>
    simp [maximum,seen,mean,meanBinary,parsed,image,Goal.label,Image.children,intOp,
      compared,Image.num,Image.yes]

end Makoto.S1.HostReserve.VC.PushAudit.CheckedExample

private def byteRoutine (wide : Bool) : Func :=
  let t : Schema.Ty := .Int .U8
  let types : List Schema.Ty := [t,(if wide then .Int .Usize else .Vec t),.Vec t,.Bool,.Vec t]
  let locals := types.zipIdx.map fun x => LocalDecl.mk (.Temp x.2) x.1 false (x.2 == 2) span
  let view : Schema.Spec := ⟨.View ⟨.Result,.Vec t,span⟩,.Seq t,span⟩
  let same := fun s => (⟨.Binary .Eq view ⟨s,.Seq t,span⟩,.Bool,span⟩ : Schema.Spec)
  let outcome := choiceOf (same .SeqEmpty) (same (.SeqLit [⟨.Local 0,t,span⟩]))
  let code : Block :=
    [⟨.Call (some 4) (.Fn 0) [] [],0,span⟩,⟨.Let 2 (.Use (.Move 4)),1,span⟩,
     ⟨HostReserve.kind 3 1 2 (.Const (.Int "1" .Usize)),2,span⟩,
     ⟨.If (.Copy 3) [⟨.Call none (.Fn 2) [.Mut ⟨2,[]⟩,.Value (.Copy 0)] [],4,span⟩] [],3,span⟩,
     ⟨.Return (some (.Move 2)),5,span⟩]
  ⟨⟨"push","byte"⟩,true,false,false,false,[],if wide then [⟨0,.Value⟩,⟨1,.Value⟩] else [⟨0,.Value⟩],
    .Vec t,locals,[],[⟨outcome,.Inline,span⟩],none,[],[.Alloc],some code,none,false,span⟩

private def byteProgram (ops : List Func) (wide : Bool) : Schema.Program :=
  ⟨"push",["src/main.mkt"],[],[],[],[],ops ++ [byteRoutine wide],[],some 3⟩

private def exercise (p : Schema.Program) (x y a b : Bool) : IO Unit := do
  let req := input x y a b
  let .success out := HostReserve.enter p req | failCase "execution"
  let expected := if a then (if b then [bit x,bit y] else [bit x]) else []
  let id := if a then some (if b then 2 else 1) else none
  let steps := if a then (if b then 9 else 8) else 5
  let fuel := steps + (if a then 2 else 1)
  unless out.value == .node (.vec id expected.length) expected &&
      out.memory.host.calls.live.store.retired == (if a && b then [1] else []) &&
      out.state.ticks == steps && out.history.length == fuel &&
      out.memory.next == (if a then 2 else 1) do failCase "values, owners or cost"
  for cut in [{req with budget := ⟨steps-1,1⟩},{req with fuel := fuel-1}] do
    let .rejected .limit .. := HostReserve.enter p cut | failCase "missed limit"

private def allBytes : IO Unit := do
  let some ops := [.VecNew,.VecTryReserve,.VecPush].mapM (Heap.Contracts.record (.Int .U8) "u8")
    | failCase "byte records"
  let bs ← bytes (byteProgram ops false)
  let some p := PushAudit.verify bs ⟨6,1⟩ 3 | failCase "byte audit"
  for i in List.range 256 do
    for grant in [false,true] do
      let x := number i .U8
      let req := {(input false false grant false) with args := [x]}
      let .success out := HostReserve.enter p req | failCase "byte execution"
      let want := if grant then Full.Value.node (.vec (some 1) 1) [x] else .node (.vec none 0) []
      unless out.value == want && out.memory.next == 1 do failCase "byte result"
  let wide ← bytes (byteProgram ops true)
  let some q := Raw.decodeAll wide | failCase "wide decoder"
  unless PushAudit.admissible q 3 && !(PushAudit.rows q ⟨6,1⟩ 3) &&
      (PushAudit.verify wide ⟨6,1⟩ 3).isNone do failCase "unsupported input"
  let other := ops.modify 2 (fun g => {g with intrinsic := some (.Heap .VecInsert)})
  let changed ← bytes (byteProgram other false)
  let some r := Raw.decodeAll changed | failCase "substitution decoder"
  if PushAudit.admissible r 3 || (PushAudit.verify changed ⟨6,1⟩ 3).isSome then
    failCase "unsupported operation"

def main : IO Unit := do
  let some ops := [.VecNew,.VecTryReserve,.VecPush].mapM (Heap.Contracts.record .Bool "bool")
    | failCase "records"
  let bs ← bytes (program ops 0)
  let b : Budget := ⟨9,1⟩
  let some p := PushAudit.verify bs b 3 | failCase "sequence audit"
  if Bounded.trial p ⟨3,[bit false,bit true],b,0,0,Effects.World.finite [],Calls.noInput⟩ then
    failCase "expected additional case"
  for x in [false,true] do
    for y in [false,true] do
      for a in [false,true] do
        for grant in [false,true] do exercise p x y a grant
  for edit in [1,2,3,4,5,6,7,9,12] do
    let changed ← bytes (program ops edit)
    let some q := Raw.decodeAll changed | failCase s!"undecodable edit {edit}"
    unless PushAudit.admissible q 3 && !(PushAudit.rows q b 3) &&
        (PushAudit.verify changed b 3).isNone do failCase s!"unchecked outcome {edit}"
    if edit == 6 || edit == 7 then
      let .rejected .invalid .. := HostReserve.entry changed (input false true (edit == 7) false)
        | failCase "unreserved push"
  for edit in [8,10,11] do
    let changed ← bytes (program ops edit)
    let some q := Raw.decodeAll changed | failCase s!"undecodable policy edit {edit}"
    if PushAudit.admissible q 3 || (PushAudit.verify changed b 3).isSome then
      failCase s!"unsupported declaration, effect or instruction {edit}"
  if (PushAudit.verify bs ⟨8,1⟩ 3).isSome || (PushAudit.verify bs b 2).isSome ||
      PushAudit.rows p b 2 then failCase "exhausted bounds"
  for changed in [bs.dropLast,bs ++ [10]] do
    if (PushAudit.verify changed b 3).isSome then failCase "byte edit"
  allBytes
  IO.println "Two decoded vector packages, 528 returns and 32 limits."
  IO.println "Nine rejected outcomes, five unsupported edits, two bound cutoffs and two byte edits."
