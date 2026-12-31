import HostProjectedEdgeTable
import HeapRecords

/-! The caller moves a nested vector and offers an exclusive loan
    to one of two sites, then calls again on the restored vector. The
    callee observes the index through a shared loan. -/
open Makoto.S1 Schema Raw Full HostReserve.Projected
set_option autoImplicit false
set_option maxRecDepth 8192

private def failAt {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private def sp : Schema.Span := ⟨0,0,0⟩
private def word : Schema.Ty := .Int .I64
private def row : Schema.Ty := .Vec word
private def rows : Schema.Ty := .Vec row
private def size : Schema.Ty := .Int .Usize
private def clause (prop : Spec) : Clause := ⟨prop,.Inline,sp⟩
private def arg (i : Nat) : Spec := ⟨.Lift ⟨.Local i,size,sp⟩,.MathInt,sp⟩
private def literal (s : String) : Spec := ⟨.Int s,.MathInt,sp⟩
private def limit (i : Nat) (k : String) : Spec := ⟨.Binary .Lt (arg i) (literal k),.Bool,sp⟩

private def guardIndex (i j : Nat) : Clause :=
  let xs : Spec := ⟨.View ⟨.Local j,rows,sp⟩,.Seq row,sp⟩
  clause ⟨.Binary .Lt (arg i) ⟨.SeqLen xs,.MathInt,sp⟩,.Bool,sp⟩

private def caller (edit : Nat) : Func :=
  let types : List Schema.Ty := [rows,size,size,size,.Bool,rows,size,size]
  let locals := types.zipIdx.map fun x => LocalDecl.mk (.Temp x.2) x.1 false (x.2 == 5) sp
  let call := fun dst site operand => Stmt.mk (.Call (some dst) (.Fn 2)
    [.Value operand,.Mut ⟨5,[]⟩,.Shared ⟨1,[]⟩] []) site sp
  let first : Schema.Operand := match edit with
    | 1 | 7 => .Copy 3
    | 6 => .Const (.Int "23" .Usize)
    | _ => .Copy 2
  let choose : Schema.Operand := if edit == 7 then .Const (.Bool false) else .Copy 4
  let body : Block := [⟨.Let 5 (.Use (.Move 0)),0,sp⟩,
    ⟨.If choose [call 6 2 first] [call 6 3 (.Copy 2)],1,sp⟩,
    call 7 4 (.Copy (if edit == 2 then 3 else 2)),⟨.Return (some (.Move 5)),5,sp⟩]
  let pre := [guardIndex 1 0] ++ if edit == 3 then [] else [clause (limit 2 "24")]
  let result : Spec := ⟨.Result,rows,sp⟩
  let before : Spec := ⟨.Old ⟨.Local 0,rows,sp⟩,rows,sp⟩
  let post := [clause ⟨.Binary .Eq result before,.Bool,sp⟩]
  ⟨⟨"edges","caller"⟩,true,false,false,false,[],(List.range 5).map (⟨·,.Value⟩),
    rows,locals,pre,post,none,[],[.Alloc],some body,none,false,sp⟩

private def child (edit : Nat) : Func :=
  let types : List Schema.Ty := [size,rows,size,.Bool,size]
  let locals := types.zipIdx.map fun x => LocalDecl.mk (.Temp x.2) x.1 false false sp
  let body : Block := [⟨.BoundsCheck 4 (.Copy 2) ⟨1,[]⟩,10,sp⟩,
    ⟨.Call (some 3) (.Fn 0) [.Mut ⟨1,[.Index 4]⟩,.Value (.Copy 0)] [],11,sp⟩,
    ⟨.Return (some (.Copy 0)),12,sp⟩]
  let weak : Spec := ⟨.Binary .Le (arg 0) (literal "24"),.Bool,sp⟩
  let entails : Spec := ⟨.Binary .Implies weak weak,.Bool,sp⟩
  let demands := [guardIndex 2 1,clause (limit 0 (if edit == 4 then "23" else "24")),
    clause ⟨.Binary .And weak entails,.Bool,sp⟩] ++
    if edit == 5 then [clause ⟨.Bool false,.Bool,sp⟩] else []
  ⟨⟨"edges","child"⟩,true,false,false,false,[],[⟨0,.Value⟩,⟨1,.RefMut⟩,⟨2,.Ref⟩],
    size,locals,demands,[],none,[],[.Alloc],some body,none,false,sp⟩

private def bytes (op : Func) (edit : Nat) : IO (List UInt8) := do
  let p : Schema.Program :=
    ⟨"edges",["src/main.mkt"],[],[],[],[],[op,caller edit,child edit],[],some 1⟩
  let some (n,w) := Windows.CoreBytes.encode 512 (Schema.encode p) | failAt "encode"
  return (List.range n).map fun j => (w >>> (8*j)).toUInt8

private def obs : HostBox.Obs := fun _ _ => []
private def input (r : Nat) (flag grant : Bool) (request := 23) : HostBox.Request obs :=
  let child := Full.Value.node (.vec (some 2) 2) [number 9 .I64]
  let outer := Full.Value.node (.vec (some 1) 3) [child]
  ⟨1,[outer,number 0 .Usize,number request .Usize,number 42 .Usize,bit flag],⟨r,r+1⟩,r,
    fun _ => grant,17,(fun _ a => Host.fallback obs a.call a.initial),
    Effects.World.finite [],Calls.noInput⟩

def main : IO Unit := do
  let some op := Heap.Contracts.record word "i64" .VecTryReserve | failAt "intrinsic"
  let bs ← bytes op 0
  let some p := Edge.verify bs 16 32 12 | failAt "table"
  let some (f,r,_) := Callee.packet bs p 16 32 12 1 | failAt "caller"
  let some (facts,qs) := Edge.emit p f 1 32 | failAt "no obligations"
  let gs := Edge.goals f facts qs
  unless qs.map (·.site) == [3,4,2,4] && qs.all (fun q => q.caller == 1 && q.child == 2)
      && gs.length == 12 && facts.length == 2 && gs.all (fun ob =>
        decide (ob.cls = .precondition) && ob.hyps == facts && ob.closed p &&
        ob.binders.length == 5 && (ob.binders[0]?).any (fun b => decide (b.ty = .Slice (.Slice word)))) do
    failAt "wrong binders, site order or obligation count"
  let some ob := gs.head? | failAt "no precondition"
  if ({ob with binders := ob.binders.drop 1} : Goal.Obligation).closed p then failAt "open goal"
  if Edge.accepts f 1 facts qs || (Edge.verify bs 16 1 12).isSome then failAt "short allowance"
  for flag in [false,true] do
    for grant in [false,true] do
      let a := input r flag grant
      let some _ := Callee.qualify bs a 16 32 12 | failAt "caller admission"
      let .success out := HostReserve.Projected.enter p a | failAt "execution"
      unless out.history.length == r && out.memory.next == (if grant then 18 else 19) &&
        Calls.engine.books out.memory.host.calls == (if grant then [2] else []) do failAt "history"
  for edit in [1,2,3,4,5,6] do
    let altered ← bytes op edit
    let some q := Callee.verify altered 16 32 12 | failAt s!"lost independent coverage {edit}"
    let a := input r true false (if edit == 3 then 42 else 23)
    let some _ := Callee.qualify altered a 16 32 12 | failAt "no admissible counterexample"
    let .success out := HostReserve.Projected.enter q a | failAt "lost execution"
    let loans := out.history.filter fun m => m.host.calls.live.fid == 2
    let seen := loans.map fun m => m.host.calls.live.store.locals[0]?
    let sent := fun n => List.replicate 3 (some (number n .Usize))
    unless seen == sent (if edit == 1 || edit == 3 then 42 else 23) ++
        sent (if edit == 2 || edit == 3 then 42 else 23) do failAt "wrong lent values"
    if (Edge.verify altered 16 32 12).isSome then failAt s!"missing edge check {edit}"
  let dead ← bytes op 7
  let some q := Edge.verify dead 16 32 12 | failAt "proved false arm"
  let some (_,seen) := Edge.emit q (caller 7) 1 32 | failAt "false arm obligations"
  unless seen.map (·.site) == [3,4] do failAt "bad pruning"
  if (Edge.verify bs.dropLast 16 32 12).isSome then failAt "truncated"
  IO.println "12 closed preconditions at four calls across both branches, grants and refusals."
  IO.println "Rejected six changed transfers, a missing binder, short proof and scan bounds, and truncation."
