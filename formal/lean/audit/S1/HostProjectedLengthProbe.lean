import HostProjectedLengthAdmission
import HeapRecords

/-! A whole vector is moved, lent exclusively, then indexed twice:
    the row is checked against its actual count, the column against the
    fixed array type. A retry forwards both checked indices. -/
open Makoto.S1 Schema Raw Full HostReserve.Projected
set_option autoImplicit false
set_option maxRecDepth 8192

private def failAt {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private def span : Schema.Span := ⟨0,0,0⟩
private def word : Schema.Ty := .Int .I64
private def row : Schema.Ty := .Array (.Vec word) 2
private def matrix : Schema.Ty := .Vec row
private def usize : Schema.Ty := .Int .Usize
private def ids := [1,2]

private def sizeGuard (edit : Nat) : Clause :=
  let i : Spec := ⟨.Lift ⟨.Local (if edit == 2 then 3 else 1),usize,span⟩,.MathInt,span⟩
  let rows : Spec := ⟨.Local 0,matrix,span⟩
  let seq : Spec := ⟨.View rows,.Seq row,span⟩
  let count : Spec := ⟨.SeqLen seq,.MathInt,span⟩
  ⟨⟨.Binary .Lt i count,.Bool,span⟩,.Inline,span⟩

private def helper (edit : Nat) : Func :=
  let size := if edit == 7 then Schema.Ty.Slice row else matrix
  let types : List Schema.Ty := [size,usize,usize,usize,.Bool,usize,usize,.Bool,.Bool]
  let locals := types.zipIdx.map fun x => LocalDecl.mk (.Temp x.2) x.1 false false span
  let call : Stmt := ⟨.Call (some 8) (.Fn 2)
    [.Mut ⟨0,[]⟩,.Value (.Copy (if edit == 4 then 3 else 5)),.Value (.Copy 6),
     .Value (.Copy 3),.Value (.Const (.Bool false))] [],14,span⟩
  let body : Block := [⟨.BoundsCheck 5 (.Copy 1) ⟨0,[]⟩,10,span⟩,
    ⟨.BoundsCheck 6 (.Copy 2) ⟨0,[.Index 5]⟩,11,span⟩,
    ⟨.Call (some 7) (.Fn 0) [.Mut ⟨0,[.Index 5,.Index 6]⟩,.Value (.Copy 3)] [],12,span⟩,
    ⟨.If (.Copy 4) [call] [],13,span⟩,⟨.Return (some (.Copy 7)),15,span⟩]
  ⟨⟨"length","grow"⟩,true,false,false,false,[],
    [⟨0,.RefMut⟩,⟨1,.Value⟩,⟨2,.Value⟩,⟨3,.Value⟩,⟨4,.Value⟩],
    .Bool,locals,[],[],none,[],[.Alloc],some body,none,false,span⟩

private def caller (edit : Nat) : Func :=
  let types : List Schema.Ty := [matrix,usize,usize,usize,.Bool,matrix,usize,.Bool]
  let locals := types.zipIdx.map fun x => LocalDecl.mk (.Temp x.2) x.1 false (x.2 == 5) span
  let reset : Block := if edit == 3 then [⟨.Let 6 (.Use (.Copy 3)),8,span⟩] else []
  let code : Block := [⟨.Let 5 (.Use (.Move 0)),0,span⟩,
    ⟨.Let 6 (.Use (.Copy 1)),1,span⟩] ++ reset ++
    [⟨.Call (some 7) (.Fn 2)
      [.Mut ⟨5,[]⟩,.Value (.Copy 6),.Value (.Copy 2),.Value (.Copy 3),.Value (.Copy 4)] [],
      2,span⟩,⟨.Return (some (.Move 5)),3,span⟩]
  let col : Spec := ⟨.Local 2,usize,span⟩
  let upper : Spec := ⟨.Int (if edit == 5 then "3" else "2"),usize,span⟩
  let columns : Clause := ⟨⟨.Binary .Lt col upper,.Bool,span⟩,.Inline,span⟩
  let clauses := [columns] ++ (if edit == 1 then [] else [sizeGuard edit]) ++
    (if edit == 6 then [⟨⟨.Bool false,.Bool,span⟩,.Inline,span⟩] else [])
  ⟨⟨"length","outer"⟩,true,false,false,false,[],(List.range 5).map (⟨·,.Value⟩),
    matrix,locals,clauses,[],none,[],[.Alloc],some code,none,false,span⟩

private def bytes (op : Func) (edit : Nat) : IO (List UInt8) := do
  let p : Schema.Program :=
    ⟨"length",["src/main.mkt"],[],[],[],[],[op,caller edit,helper edit],[],some 1⟩
  let some (n,w) := Windows.CoreBytes.encode 512 (Schema.encode p) | failAt "encoding"
  return (List.range n).map fun j => (w >>> (8*j)).toUInt8

private def obs : HostBox.Obs := fun _ _ => []
private def rows (count picked : Nat) (grow : Bool) : Full.Value :=
  let cell := fun id =>
    let replace := grow && id == picked
    Full.Value.node (if replace then .vec (some (10+2*count)) 24 else .vec (some id) 2)
      [number id .I64]
  let xs := (List.range count).map fun i =>
    Full.Value.node .array [cell (10+2*i),cell (11+2*i)]
  .node (.vec (some 1) (count+3)) xs

private def request (r count i j n : Nat) (retry first second : Bool) : HostBox.Request obs :=
  ⟨1,[rows count 0 false,number i .Usize,number j .Usize,number n .Usize,bit retry],⟨r,r+1⟩,r,
    fun k => if k == 17 then first else second,17,(fun _ a => Host.fallback obs a.call a.initial),
    Effects.World.finite [],Calls.noInput⟩

private def good (bs : List UInt8) (r count i j : Nat) : IO Unit := do
  let picked := 10+2*i+j
  unless (Lengths.qualify bs (request r count i j 23 true true false) ids 12 r).isSome do
    failAt "valid entry"
  for n in [1,23,18446744073709551615] do
    for retry in [false,true] do
      for first in [false,true] do
        for second in [false,true] do
          let req := request r count i j n retry first second
          let .success out := HostReserve.Projected.entry bs req | failAt "execution"
          let grow := n == 23 && (first || (retry && second))
          let draws := if n != 23 then 0 else if retry && !first then 2 else 1
          unless out.value == rows count picked grow &&
              Calls.engine.books out.memory.host.calls == (if grow then [picked] else []) &&
              out.memory.next == 17 + draws && decide (out.history.length ≤ r) do failAt "ownership"

def main : IO Unit := do
  let some op := Heap.Contracts.record word "i64" .VecTryReserve | failAt "missing intrinsic"
  let bs ← bytes op 0
  let some (_,_,_,r) := Lengths.verify bs 1 ids 12 24 | failAt "no length certificate"
  unless r == 17 do failAt s!"unexpected price {r}"
  if (Ranges.verify bs 1 ids 12 r).isSome then failAt "literal-only control"
  for (count,i,j) in [(1,0,0),(3,1,0),(8,7,1)] do
    good bs r count i j
  let slice ← bytes op 7
  unless (Lengths.verify slice 1 ids 12 r).isSome do failAt "slice certificate"
  good slice r 5 4 1
  for (count,i,j,site,time) in [(0,0,1,10,4),(1,1,1,10,4),(3,5,0,10,4),
      (3,18446744073709551615,0,10,4),(3,2,2,11,5)] do
    let bad := request r count i j 23 true true true
    if (Lengths.qualify bs bad ids 12 r).isSome then failAt "length confused with capacity"
    let .rejected .bounds loc tick := HostReserve.Projected.entry bs bad | failAt "index fault"
    unless loc == site && tick == time do failAt s!"selector location {loc} {tick}"
  for edit in [1,2,3,4,5] do
    let bad ← bytes op edit
    let some (p,root,_,cost) := Controls.measure bad 1 ids 12 24 | failAt s!"lost rank {edit}"
    if (Lengths.verify bad 1 ids 12 24).isSome then failAt s!"accepted edit {edit}"
    let i := if edit ≤ 2 then 3 else 1
    let j := if edit == 5 then 2 else 1
    let n := if edit == 2 then 1 else 23
    let req := request cost 3 i j n true true false
    unless Lengths.acceptsInputs p root req.args do failAt s!"failed input guard {edit}"
    let .rejected .bounds loc tick := HostReserve.Projected.entry bad req
      | failAt s!"edit {edit} did not fail bounds"
    let site := if edit == 5 then 11 else 10
    let time := if edit == 3 || edit == 5 then 5 else if edit == 4 then 9 else 4
    unless loc == site && tick == time do failAt s!"edit {edit} failed at {loc} {tick}"
  let extra ← bytes op 6
  let ok := request r 3 2 1 23 true false true
  unless (Lengths.verify extra 1 ids 12 r).isSome do failAt "external clause"
  if (Lengths.qualify extra ok ids 12 r).isSome then failAt "omitted clause"
  for bad in [bs.dropLast,bs ++ [10]] do
    if (Lengths.verify bad 1 ids 12 r).isSome then failAt "malformed bytes"
  for bad in [{ok with fuel := r-1},{ok with budget := ⟨r-1,r+1⟩},
      {ok with budget := ⟨r,r⟩}] do
    if (Lengths.qualify bs bad ids 12 r).isSome then failAt "resource check"
  IO.println "Checked 96 vector and slice loan paths with length guards, exact owners and recursive retries."
  IO.println "Rejected 5 faulty programs, 5 bad indices, an unsupported contract, 2 byte edits and 3 short budgets."
