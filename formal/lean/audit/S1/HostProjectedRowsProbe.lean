import HostProjectedRowsAdmission
import HeapRecords

/-! Reserve the chosen buffer under three dynamic row indices.
    Row lengths differ within the same argument. Check the same
    path again after changing the capacity. -/
open Makoto.S1 Schema Raw Full HostReserve.Projected
set_option autoImplicit false
set_option maxRecDepth 8192

private def failAt {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private def span : Schema.Span := ⟨0,0,0⟩
private def word : Schema.Ty := .Int .I64
private def buffer : Schema.Ty := .Vec word
private def row : Schema.Ty := .Vec buffer
private def page : Schema.Ty := .Vec row
private def matrix : Schema.Ty := .Vec page
private def usize : Schema.Ty := .Int .Usize
private def ids := [1]

private def idx (i : Nat) : Spec := ⟨.Lift ⟨.Local i,usize,span⟩,.MathInt,span⟩
private def viewOf (base : Spec) (ty : Schema.Ty) : Spec := ⟨.View base,.Seq ty,span⟩
private def guardAt (i : Nat) (xs : Spec) : Clause :=
  let size : Spec := ⟨.SeqLen xs,.MathInt,span⟩
  ⟨⟨.Binary .Lt (idx i) size,.Bool,span⟩,.Inline,span⟩

private def body (edit : Nat) : Func :=
  let types := [matrix,usize,usize,usize,usize,matrix,usize,usize,usize,.Bool,usize]
  let locals := types.zipIdx.map fun x => LocalDecl.mk (.Temp x.2) x.1 false (x.2 == 5) span
  let first := viewOf ⟨.Local 0,matrix,span⟩ page
  let second := viewOf ⟨.SeqIndex first (idx 1),page,span⟩ row
  let third := viewOf ⟨.SeqIndex second (idx (if edit == 2 then 1 else 2)),row,span⟩ buffer
  let clauses := [guardAt 1 first,guardAt 2 second] ++
    (if edit == 1 then [] else [guardAt (if edit == 3 then 4 else 3) third])
  let code : Block := [
    ⟨.Let 5 (.Use (.Move 0)),0,span⟩,
    ⟨.BoundsCheck 6 (.Copy 1) ⟨5,[]⟩,1,span⟩,
    ⟨.BoundsCheck 7 (.Copy 2) ⟨5,[.Index 6]⟩,2,span⟩,
    ⟨.BoundsCheck 8 (.Copy (if edit == 4 then 4 else 3)) ⟨5,[.Index 6,.Index 7]⟩,3,span⟩,
    ⟨.Call (some 9) (.Fn 0) [.Mut ⟨5,[.Index 6,.Index 7,.Index 8]⟩,.Value (.Copy 4)] [],4,span⟩,
    ⟨.BoundsCheck 10 (.Copy (if edit == 5 then 4 else 3)) ⟨5,[.Index 6,.Index 7]⟩,5,span⟩,
    ⟨.Return (some (.Move 5)),6,span⟩]
  ⟨⟨"rows","reserve"⟩,true,false,false,false,[],(List.range 5).map (⟨·,.Value⟩),
    matrix,locals,clauses,[],none,[],[.Alloc],some code,none,false,span⟩

private def bytes (op : Func) (edit : Nat) : IO (List UInt8) := do
  let p : Schema.Program :=
    ⟨"rows",["src/main.mkt"],[],[],[],[],[op,body edit],[],some 1⟩
  let some (n,w) := Windows.CoreBytes.encode 512 (Schema.encode p) | failAt "encoding"
  return (List.range n).map fun j => (w >>> (8*j)).toUInt8

private def obs : HostBox.Obs := fun _ _ => []
private def rows (picked : Nat) : Full.Value :=
  let cell := fun id : Nat =>
    Full.Value.node (if id == picked then .vec (some 17) 24 else .vec (some id) 2)
      [number id .I64]
  .node (.vec (some 1) 8) [
    .node (.vec (some 2) 4) [.node (.vec (some 4) 5) [cell 10,cell 11,cell 12],
      .node (.vec (some 5) 4) [cell 13]],
    .node (.vec (some 3) 3) [.node (.vec (some 6) 8) [cell 14,cell 15,cell 16]]]

private def request (r i j k n : Nat) (yes : Bool) : HostBox.Request obs :=
  ⟨1,[rows 0,number i .Usize,number j .Usize,number k .Usize,number n .Usize],⟨r,r+1⟩,r,
    (fun _ => yes),17,(fun _ a => Host.fallback obs a.call a.initial),
    Effects.World.finite [],Calls.noInput⟩

def main : IO Unit := do
  let some op := Heap.Contracts.record word "i64" .VecTryReserve | failAt "missing intrinsic"
  let bs ← bytes op 0
  let some (_,_,_,rank) := Controls.measure bs 1 ids 12 20 | failAt "rank"
  let some (_,_,_,r) := Rows.verify bs 1 ids 12 20 | failAt "no certificate"
  unless r == rank do failAt "changed rank"
  if (Lengths.verify bs 1 ids 12 20).isSome then failAt "whole-row control"
  IO.println s!"Rows checked {bs.length} bytes at rank {r}."
  for (i,j,k,picked) in [(0,0,2,12),(0,1,0,13),(1,0,1,15)] do
    for n in [1,23,18446744073709551615] do
      for yes in [false,true] do
        let req := request r i j k n yes
        unless (Rows.qualify bs req ids 12 20).isSome do failAt "admission"
        let .success out := HostReserve.Projected.entry bs req | failAt "execution"
        let grow := n == 23 && yes
        let draws := if n == 23 then 1 else 0
        unless out.value == rows (if grow then picked else 0) &&
            Calls.engine.books out.memory.host.calls == (if grow then [picked] else []) &&
            out.memory.next == 17 + draws && out.history.length == r do failAt "ownership"
  IO.println "Accepted eighteen executions of three nested dynamic indices."
  for (i,j,k,site) in [(2,0,0,1),(1,1,0,2),(0,1,1,3),(0,0,3,3),
      (0,1,18446744073709551615,3)] do
    let req := request r i j k 23 true
    if (Rows.qualify bs req ids 12 20).isSome then failAt "accepted unused capacity"
    let .rejected .bounds loc tick := HostReserve.Projected.entry bs req | failAt "index fault"
    unless loc == site && tick == site+1 do failAt s!"expected {site}, found {loc} at {tick}"
  for edit in [1,2,3,4,5] do
    let bad ← bytes op edit
    let some (p,f,_,cost) := Controls.measure bad 1 ids 12 20 | failAt s!"lost rank {edit}"
    if (Rows.verify bad 1 ids 12 20).isSome then failAt s!"accepted edit {edit}"
    let req := request cost 0 1 (if edit < 4 then 1 else 0) (if edit == 3 then 0 else 23) true
    unless Rows.test p f req.args do failAt s!"premise {edit}"
    let .rejected .bounds loc tick := HostReserve.Projected.entry bad req
      | failAt s!"expected index fault {edit}"
    let expected := if edit == 5 then 5 else 3
    unless loc == expected && tick == expected+1 do failAt s!"edit {edit} at {loc} {tick}"
  let valid := request r 0 0 1 23 true
  for bad in [bs.dropLast,bs ++ [10]] do
    if (Rows.verify bad 1 ids 12 20).isSome then failAt "malformed bytes"
  for bad in [{valid with fuel := r-1},{valid with budget := ⟨r-1,r+1⟩},
      {valid with budget := ⟨r,r⟩}] do
    if (Rows.qualify bs bad ids 12 20).isSome then failAt "resource check"
  IO.println "Rejected five short rows, five programs with index faults, two byte changes and three short budgets."
