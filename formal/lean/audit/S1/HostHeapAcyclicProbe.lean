import HostHeapAcyclicNamed
import HeapRecords

/-! The caller takes an exclusive slice of arbitrary length. Two loans
    into the same slice go to a helper with an independent reserve and
    box allocation. A separate body can diverge. -/
open Makoto.S1 Schema Raw Full HostReserve.StaticBox Lap Nested.Acyclic
set_option autoImplicit false
set_option maxRecDepth 8192

private def failAt {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private def span : Schema.Span := ⟨0,0,0⟩
private def word : Schema.Ty := .Int .I64
private def size : Schema.Ty := .Int .Usize
private def vec : Schema.Ty := .Vec word
private def high : Nat := 18446744073709551615

private def locals (types : List Schema.Ty) (mutable : Bool) :=
  types.zipIdx.map fun x => LocalDecl.mk (.Temp x.2) x.1 false (x.2 == 4 && mutable) span

private def helper (edit : Nat) : Func :=
  let vars := locals [word,word,size,vec,vec,.Bool,.Option (.Box word),.Box word] (edit != 1)
  let code : Block := [
    ⟨.Call (some 3) (.Fn 0) [] [],0,span⟩,
    ⟨.Let 4 (.Use (.Move 3)),1,span⟩,
    ⟨HostReserve.kind 5 1 4 (.Copy (if edit == 2 then 1 else 2)),2,span⟩,
    ⟨.Drop ⟨4,[]⟩,3,span⟩,
    ⟨.Call (some 6) (.Fn 2) [.Value (.Copy 0)] [],4,span⟩,
    ⟨.Switch (.Move 6)
      [⟨.Bind 1 [some 7],[⟨.Drop ⟨if edit == 3 then 3 else 7,[]⟩,6,span⟩]⟩,⟨.None,[]⟩],5,span⟩,
    ⟨.Return (some (.Copy 5)),7,span⟩]
  ⟨⟨"clock","reserve"⟩,true,false,false,false,[],[⟨0,.RefMut⟩,⟨1,.RefMut⟩,⟨2,.Value⟩],
    .Bool,vars,[],[],none,[],[.Alloc],some code,none,false,span⟩

private def promise (edit : Nat) : Clause :=
  let x : Schema.Spec := ⟨.Local 0,.Slice word,span⟩
  let y : Schema.Spec := ⟨.Local (if edit == 4 then 1 else 0),.Slice word,span⟩
  let len := fun value => Schema.Spec.mk (.SeqLen ⟨.View value,.Seq word,span⟩) .MathInt span
  let before := len ⟨.Old y,.Slice word,span⟩
  ⟨⟨.Binary (if edit == 5 then .Ne else .Eq) (len x) before,.Bool,span⟩,.Inline,span⟩

private def caller (edit : Nat) : Func :=
  let vars := locals [.Slice word,size,size,size,.Bool,size,.Bool,size,size,.Bool,size,.Bool,.Bool] false
  let root : Schema.Place := ⟨0,[]⟩
  let stop : Block := [⟨.Return (some (.Copy 4)),12,span⟩]
  let call : StmtKind := .Call (some 12) (.Fn 4)
    [.Mut ⟨0,[.Index 7]⟩,.Mut ⟨0,[.Index (if edit == 6 then 7 else 10)]⟩,.Value (.Copy 3)] []
  let inner : Block := [
    ⟨.BoundsCheck 10 (.Copy 2) root,8,span⟩,
    ⟨.Let 11 (.Binary (if edit == 7 then .Eq else .Ne) (.Copy 7) (.Copy 10)),9,span⟩,
    ⟨.If (.Copy 11) [⟨call,11,span⟩] stop,10,span⟩]
  let outer : Block := [
    ⟨.BoundsCheck 7 (.Copy 1) root,4,span⟩,
    ⟨.Let 8 (.Len root),5,span⟩,
    ⟨.Let 9 (.Binary .Lt (.Copy 2) (.Copy 8)),6,span⟩,
    ⟨.If (.Copy 9) inner stop,7,span⟩]
  let code : Block := [
    ⟨.Let 4 (.Use (.Const (.Bool false))),0,span⟩,
    ⟨.Let 5 (.Len root),1,span⟩,
    ⟨.Let 6 (.Binary .Lt (.Copy 1) (.Copy 5)),2,span⟩,
    ⟨.If (.Copy 6) outer stop,3,span⟩,
    ⟨.Return (some (.Copy 12)),13,span⟩]
  ⟨⟨"clock","choose"⟩,true,false,false,false,[],
    [⟨0,.RefMut⟩,⟨1,.Value⟩,⟨2,.Value⟩,⟨3,.Value⟩],.Bool,vars,[],[promise edit],none,[],
    [.Alloc],some code,none,false,span⟩

private def other (edit : Nat) : Func :=
  let args : List Schema.Ty := if edit == 9 then [.Bool,.Option (.Box vec)] else [.Bool]
  let again : StmtKind := if edit == 11 then .Call none (.Fn 5) [.Value (.Copy 0)] []
    else .While [] (.Copy 0) [] [] [] false
  let code : Block := [⟨again,1,span⟩,⟨.Return none,2,span⟩]
  let params : List Schema.Param := args.zipIdx.map fun x => ⟨x.2,if x.2 == 0 then .Value else .RefMut⟩
  ⟨⟨"clock","spin"⟩,true,false,false,false,[],params,
    .Unit,locals args false,[],if edit == 10 then [promise 0] else [],none,[],[],some code,none,
    edit != 8 && edit != 11,span⟩

private def bytes (ops : List Func) (edit : Nat) : IO (List UInt8) := do
  let p : Schema.Program :=
    ⟨"clock",["src/main.mkt"],[],[],[],[],ops ++ [caller edit,helper edit,other edit],[],some 3⟩
  let some (n,w) := Windows.CoreBytes.encode 512 (Schema.encode p) | failAt "encoding"
  return (List.range n).map fun j => (w >>> (8*j)).toUInt8

private def obs : HostBox.Obs := fun _ _ => []

private def run (p : Schema.Program) (cap w i j n : Nat) (a b : Bool) : IO Unit := do
  let row := Full.Value.node .array ((List.range w).map fun x => number (x+7 : Nat) .I64)
  let args := [row,number i .Usize,number j .Usize,number n .Usize]
  let req : HostBox.Request obs := ⟨3,args,budget cap,cap+1,(fun k => if k == 19 then a else b),19,
    (fun _ t => Host.fallback obs t.call t.initial),Effects.World.finite [],Calls.noInput⟩
  let .success out := HostReserve.enter p req | failAt s!"execution {w} {i} {j} {n} {a} {b}"
  let hit := decide (i < w ∧ j < w ∧ i ≠ j)
  let given := if hit then ((n != 0 && a).toNat + (if n == 0 then a else b).toNat) else 0
  unless out.value == Full.bit (hit && (n == 0 || a)) &&
      out.memory.host.calls.live.store.locals[0]? == some row &&
      out.memory.next == (if hit then 20 + (n != 0).toNat else 19) &&
      (Calls.engine.books out.memory.host.calls).mergeSort == List.range' 1 given &&
      out.history.length ≤ cap+1 && out.memory.host.calls.saved.isEmpty do
    failAt s!"receipt {w} {i} {j} {n} {a} {b}"
  for low in [{req with fuel := out.history.length-1},{req with budget := ⟨out.state.ticks-1,cap+2⟩},
      {req with budget := ⟨cap+1,if hit then 1 else 0⟩}] do
    let .rejected .limit .. := HostReserve.enter p low | failAt "resource cutoff"

def main : IO Unit := do
  let some ops := [.VecNew,.VecTryReserve,.BoxTryNew].mapM (Heap.Contracts.record word "i64")
    | failAt "allocator"
  let ids := [3,4,5]
  let bs ← bytes ops 0
  let some p := verify bs ids 5 36 | failAt "package"
  let some f := p.fns[3]? | failAt "caller"
  let some g := p.fns[4]? | failAt "helper"
  let some h := p.fns[5]? | failAt "loop"
  let some cap := cost p 36 (f.body.getD []) | failAt "cost"
  let some child := cost p 36 (g.body.getD []) | failAt "child cost"
  unless cap == 27 && child == 10 do failAt "decoded cost"
  let row := Full.Value.node .array [number 7 .I64, number 8 .I64]
  let args := [row,number 0 .Usize,number 1 .Usize,number 5 .Usize]
  let some (_,_,named) := verifyNamed bs 3 args ids 5 36 | failAt "slice promise"
  unless named == cap && f.ensures.length == 1 do failAt "named promise cost"
  if (cost p 36 (h.body.getD [])).isSome || (cost p 2 (f.body.getD [])).isSome ||
      (Across.measure p f 36).isSome then failAt "unsupported old rule or bound"
  for (w,i,j) in [(0,0,0),(1,0,0),(2,0,1),(2,1,0),(4,2,2),(4,0,high),(4,high,1),(5,4,1)] do
    for n in [0,5] do
      for a in [true,false] do
        for b in [true,false] do run p cap w i j n a b
  let spin : HostBox.Request obs := ⟨5,[Full.bit false],⟨64,1⟩,64,fun _ => true,0,
    (fun _ a => Host.fallback obs a.call a.initial),Effects.World.finite [],Calls.noInput⟩
  unless Nested.Residue.inputs p h spin.args do failAt "loop argument"
  if (verifyNamed bs 5 spin.args ids 5 36).isSome then failAt "unbounded named loop"
  let .success done := HostReserve.enter p spin | failAt "empty loop"
  unless done.value == Full.unit do failAt "loop result"
  for fuel in [0,1,2,7,64] do
    let .rejected .limit .. := HostReserve.enter p {spin with args := [Full.bit true],fuel}
      | failAt "diverging body"
  for edit in List.range' 1 11 do
    let bad ← bytes ops edit
    let some changed := Raw.decodeAll bad | failAt s!"edited Core {edit}"
    if edit >= 8 && !Nested.Apart.check changed ids 5 36 then failAt s!"ordinary scan {edit}"
    if (edit == 4 || edit == 5) && (verifyNamed bad 3 args ids 5 36).isSome then
      failAt s!"named promise edit {edit}"
    if edit == 11 && (verifyNamed bad 5 spin.args ids 5 36).isSome then failAt "recursive named cost"
    if (verify bad ids 5 36).isSome then failAt s!"edit {edit}"
  for bad in [bs.dropLast,bs ++ [10]] do
    if (verify bad ids 5 36).isSome then failAt "byte edit"
  if (verify bs [3,4] 5 36).isSome || (verify bs [3,5] 5 36).isSome ||
      (verify bs ids 5 2).isSome then failAt "incomplete scan"
  IO.println s!"Allocation package, control costs {cap} and {child}. 65 executions and 197 limits."
  IO.println "Rejected 11 decoded edits, 2 byte edits and 3 incomplete scans."
  IO.println "Named slice promise at cost 27. Rejected 2 changed claims, a loop and recursion."
