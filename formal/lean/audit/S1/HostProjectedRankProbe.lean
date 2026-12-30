import HostProjectedRankAll
import HeapRecords

/-! A reset bounds the outer loop. An argument supplied to the
    recursive call rules out further descent. A successful rank covers
    every input and grant schedule, even a refusal followed by a retry. -/
open Makoto.S1 Schema Raw Full HostReserve.Projected.Controls
set_option autoImplicit false
set_option maxRecDepth 8192

private def failAt {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private def span : Schema.Span := ⟨0,0,0⟩
private def word : Schema.Ty := .Int .I64
private def row : Schema.Ty := .Array (.Vec word) 2
private def matrix : Schema.Ty := .Array row 2
private def usize : Schema.Ty := .Int .Usize
private def ids := [1,2]
private def flag (i site : Nat) (b : Bool) : Stmt :=
  ⟨.Let i (.Use (.Const (.Bool b))),site,span⟩

private def helper (edit : Nat) : Func :=
  let types : List Schema.Ty := [row,usize,.Bool,usize,.Bool,.Bool]
  let locals := types.zipIdx.map fun x => LocalDecl.mk (.Temp x.2) x.1 false false span
  let call : Stmt := ⟨.Call (some 5) (.Fn 2)
    [.Mut ⟨0,[]⟩,.Value (.Copy 1),.Value (.Const (.Bool (edit == 4)))] [],13,span⟩
  let column : Schema.Operand := if edit == 2 then .Copy 1 else .Const (.Int "0" .Usize)
  let body : Block := [⟨.If (.Copy 2) [call] [],12,span⟩,
    ⟨.BoundsCheck 3 column ⟨0,[]⟩,10,span⟩,
    ⟨.Call (some 4) (.Fn 0) [.Mut ⟨0,[.Index 3]⟩,.Value (.Copy 1)] [],11,span⟩,
    ⟨.Return (some (.Copy 4)),14,span⟩]
  ⟨⟨"rank","retry"⟩,true,false,false,false,[],[⟨0,.RefMut⟩,⟨1,.Value⟩,⟨2,.Value⟩],
    .Bool,locals,[],[],none,[],[.Alloc],some body,none,false,span⟩

private def caller (edit : Nat) : Func :=
  let types : List Schema.Ty := [matrix,usize,.Bool,matrix,usize,.Bool,.Bool,.Bool]
  let locals := types.zipIdx.map fun x => LocalDecl.mk (.Temp x.2) x.1 false (x.2 == 3) span
  let one : Schema.Place := ⟨3,[.Index (if edit == 6 then 1 else 4)]⟩
  let body : Block := [⟨.Call (some 6) (.Fn 2)
    [.Mut one,.Value (.Copy 1),.Value (.Copy 2)] [],4,span⟩,
    ⟨.If (.Copy 6) [] [flag 7 15 true],5,span⟩,flag 5 6 (edit == 3)] ++
    (if edit == 5 then [flag 5 16 true] else [])
  let idx : Schema.Operand := .Const (.Int (if edit == 1 then "2" else "1") .Usize)
  let code : Block := [⟨.Let 3 (.Use (.Move 0)),0,span⟩,⟨.BoundsCheck 4 idx ⟨3,[]⟩,1,span⟩,
    flag 5 2 true,⟨.While [] (.Copy 5) [] [] body false,3,span⟩,
    ⟨.Return (some (.Move 3)),7,span⟩]
  ⟨⟨"rank","outer"⟩,true,false,false,false,[],[⟨0,.Value⟩,⟨1,.Value⟩,⟨2,.Value⟩],
    matrix,locals,[],[],none,[],[.Alloc],some code,none,false,span⟩

private def bytes (op : Func) (edit : Nat) : IO (List UInt8) := do
  let p : Schema.Program :=
    ⟨"rank",["src/main.mkt"],[],[],[],[],[op,caller edit,helper edit],[],some 1⟩
  let some (n,w) := Windows.CoreBytes.encode 512 (Schema.encode p) | failAt "encoding"
  return (List.range n).map fun j => (w >>> (8*j)).toUInt8

private def obs : HostBox.Obs := fun _ _ => []
private def array (grow : Bool) : Full.Value :=
  let cell := fun id =>
    Full.Value.node (if grow && id == 60 then .vec (some 71) 24 else .vec (some id) 2)
      [number id .I64]
  .node .array [.node .array [cell 40,cell 50],.node .array [cell 60,cell 70]]

private def request (r n : Nat) (retry first second : Bool) : HostBox.Request obs :=
  ⟨1,[array false,number n .Usize,bit retry],⟨r,r+1⟩,r,
    fun k => if k == 17 then first else second,17,(fun _ a => Host.fallback obs a.call a.initial),
    Effects.World.finite [],Calls.noInput⟩

def main : IO Unit := do
  let some op := Heap.Contracts.record word "i64" .VecTryReserve | failAt "missing intrinsic"
  let bs ← bytes op 0
  let some (_,_,_,r) := check bs 1 ids 12 40 | failAt "no static price"
  unless r == 29 do failAt s!"unexpected price {r}"
  for n in [0,1,23,18446744073709551615] do
    for retry in [false,true] do
      for first in [false,true] do
        for second in [false,true] do
          let req := request r n retry first second
          let .success out := HostReserve.Projected.entry bs req | failAt "execution"
          let grow := n == 23 && (first || (retry && second))
          let draws := if n != 23 then 0 else if retry && !first then 2 else 1
          unless out.value == array grow &&
              Calls.engine.books out.memory.host.calls == (if grow then [60] else []) &&
              out.memory.next == 17 + draws && decide (out.history.length ≤ r) do failAt "ownership"
  unless (check bs 1 ids 12 r).isSome do failAt "minimal search"
  if (measure bs 1 ids 12 (r-1)).isSome then failAt "short rank search"
  if (measure bs 1 ids 2 40).isSome then failAt "short syntax check"
  for table in [[1],[2],[1,2,3],[1,0,2]] do
    if (measure bs 1 table 12 40).isSome then failAt "unclosed call table"
  for bad in [bs.dropLast,bs ++ [10]] do
    if (measure bad 1 ids 12 40).isSome then failAt "byte edit"
  for (edit,site,ticks) in [(1,1,2),(2,10,8)] do
    let bad ← bytes op edit
    let some cert := measure bad 1 ids 12 40 | failAt "no resource bound"
    if (check bad 1 ids 12 40).isSome then failAt "unproved selector"
    let req := request cert.2.2.2 23 false false false
    let .rejected .bounds atSite time := HostReserve.Projected.entry bad req
      | failAt "bounds control"
    unless site == atSite && ticks == time do failAt s!"bounds location {atSite} {time}"
    if edit == 2 then
      let .success _ := HostReserve.Projected.entry bad (request cert.2.2.2 1 false true true)
        | failAt "in-range dynamic selector"
      pure ()
  for edit in [3,4,5,6] do
    let bad ← bytes op edit
    let some p := Raw.decodeAll bad | failAt "edited Core"
    if edit != 6 && !HostReserve.Projected.CallsFlow.closed p ids 12 then
      failAt "control mutation invalidates static call table"
    if (measure bad 1 ids 12 40).isSome then failAt s!"accepted edit {edit}"
  let full := request r 23 true false false
  let .success out := HostReserve.Projected.entry bs full | failAt "longest path"
  unless out.history.length == r do failAt s!"witness {out.history.length}"
  for cut in [{full with fuel := r-1},{full with budget := ⟨r,2⟩},
      {full with budget := ⟨out.state.ticks-1,r+1⟩}] do
    let .rejected .limit .. := HostReserve.Projected.entry bs cut | failAt "resource limit"
    pure ()
  IO.println s!"Checked 32 projected loop and recursive call paths with static rank {r} attained."
  IO.println "Rejected 6 Core edits, 4 call tables, 2 byte edits, 2 short searches and 3 resource limits."
