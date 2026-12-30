import HostProjectedCallsAll
import HeapRecords

/-! The root lends a dynamically selected row to a recursive callee.
    Its first reservation may fail and the second may replace backing
    storage. Check the restored tree, owner ledger and exact depth. -/
open Makoto.S1 Schema Raw Full HostReserve.Projected.CallsFlow
set_option autoImplicit false
set_option maxRecDepth 8192

private def failAt {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private def span : Schema.Span := ⟨0,0,0⟩
private def word : Schema.Ty := .Int .I64
private def row : Schema.Ty := .Vec (.Vec word)
private def matrix : Schema.Ty := .Array row 2
private def size : Schema.Ty := .Int .Usize
private def ids := [1,2]

private def child (edit : Nat) : Func :=
  let types : List Schema.Ty := [row,size,size,.Bool,size,.Bool,.Bool]
  let locals := types.zipIdx.map fun x => LocalDecl.mk (.Temp x.2) x.1 false false span
  let one : Schema.Place := ⟨0,[.Index (if edit == 1 then 1 else 4)]⟩
  let again : Stmt := ⟨.Call (some 6) (.Fn (if edit == 2 then 3 else 2))
    [.Mut ⟨0,[]⟩,.Value (.Copy 1),.Value (.Copy 2),.Value (.Const (.Bool (edit == 9)))] [],13,span⟩
  let body : Block := [⟨.BoundsCheck 4 (.Copy 1) ⟨0,[]⟩,10,span⟩,
    ⟨.Call (some 5) (.Fn 0) [.Mut one,.Value (.Copy 2)] [],11,span⟩,
    ⟨.If (.Copy 3) [again] [],12,span⟩,⟨.Return (some (.Copy (if edit == 3 then 6 else 5))),14,span⟩]
  ⟨⟨"loans","retry"⟩,true,false,false,false,[],
    [⟨0,.RefMut⟩,⟨1,.Value⟩,⟨2,.Value⟩,⟨3,.Value⟩],
    .Bool,locals,[],[],none,[],if edit == 4 then [] else [.Alloc],some body,none,false,span⟩

private def caller (edit : Nat) : Func :=
  let types : List Schema.Ty := [matrix,size,size,size,.Bool,matrix,size,.Bool,size]
  let locals := types.zipIdx.map fun x => LocalDecl.mk (.Temp x.2) x.1 false (x.2 == 5) span
  let place : Schema.Place := ⟨5,[.Index (if edit == 5 then 2 else 6)]⟩
  let give := if edit == 6 then Schema.Arg.Shared place else .Mut place
  let code : Block := [⟨.Let 5 (.Use (.Move 0)),0,span⟩,⟨.BoundsCheck 6 (.Copy 1) ⟨5,[]⟩,1,span⟩,
    ⟨.Call (some 7) (.Fn 2) [give,.Value (.Copy 2),.Value (.Copy 3),.Value (.Copy 4)] [],2,span⟩,
    ⟨.Let 8 (.Len (if edit == 7 then ⟨0,[]⟩ else place)),3,span⟩,
    ⟨.Return (some (.Move (if edit == 8 then 0 else 5))),4,span⟩]
  ⟨⟨"loans","caller"⟩,true,false,false,false,[],
    [⟨0,.Value⟩,⟨1,.Value⟩,⟨2,.Value⟩,⟨3,.Value⟩,⟨4,.Value⟩],
    matrix,locals,[],[],none,[],[.Alloc],some code,none,false,span⟩

private def bytes (op : Func) (edit : Nat) : IO (List UInt8) := do
  let p : Schema.Program :=
    ⟨"loans",["src/main.mkt"],[],[],[],[],[op,caller edit,child edit],[],some 1⟩
  let some (n,w) := Windows.CoreBytes.encode 512 (Schema.encode p) | failAt "encoding"
  return (List.range n).map fun j => (w >>> (8*j)).toUInt8

private def obs : HostBox.Obs := fun _ _ => []
private def array (replace : Nat) : Full.Value :=
  let cell := fun id => Full.Value.node (if id == replace then .vec (some 83) 24 else .vec (some id) 2)
    [number id .I64]
  .node .array [.node (.vec (some 81) 2) [cell 40,cell 50],
    .node (.vec (some 82) 2) [cell 60,cell 70]]

private def request (i j : Nat) (retry first second : Bool) : HostBox.Request obs :=
  ⟨1,[array 0,number i .Usize,number j .Usize,number 23 .Usize,bit retry],
    ⟨if retry then 14 else 9,if retry then 3 else 2⟩,if retry then 16 else 10,
    fun k => if k == 17 then first else second,17,(fun _ a => Host.fallback obs a.call a.initial),
    Effects.World.finite [],Calls.noInput⟩

private def test (bs : List UInt8) (i j : Nat) (retry first second : Bool) : IO Unit := do
  let req := request i j retry first second
  let .success out := HostReserve.Projected.entry bs req | failAt "execution"
  let grow := first || (retry && second)
  let old := 40+i*20+j*10
  let draws := if retry && !first then 2 else 1
  let calls := out.memory.host.calls
  unless out.value == array (if grow then old else 0) &&
      Calls.engine.books calls == (if grow then [old] else []) &&
      calls.live.store.locals[7]? == some (bit first) &&
      calls.live.store.locals[8]? == some (number 2 .Usize) &&
      calls.saved.isEmpty && calls.room+1 == req.budget.depth &&
      out.memory.stock.length + grow.toNat == req.fuel && out.memory.next == 17 + draws &&
      out.state.ticks == req.budget.steps && out.history.length == req.fuel do
    failAt s!"post {i} {j} {retry} {first} {second} {out.state.ticks} {out.history.length}"

def main : IO Unit := do
  let some op := Heap.Contracts.record word "i64" .VecTryReserve | failAt "missing intrinsic"
  let bs ← bytes op 0
  let req := request 1 0 true false true
  unless (verify bs req ids 12).isSome do failAt "table"
  unless (qualify bs req ids 12).isSome do failAt "total"
  for i in [0,1] do
    for j in [0,1] do
      for retry in [false,true] do
        unless (qualify bs (request i j retry false true) ids 12).isSome do failAt "valid selectors"
        for first in [false,true] do
          for second in [false,true] do test bs i j retry first second
  for edit in List.range' 1 8 do
    let changed ← bytes op edit
    unless (Raw.decodeAll changed).isSome do failAt "edited Core"
    if (verify changed req ids 12).isSome then failAt s!"accepted edit {edit}"
  for table in [[1],[2],[1,2,3],[1,0,2]] do
    if (verify bs req table 12).isSome then failAt "unclosed call set"
  for bad in [bs.dropLast,bs ++ [10]] do
    if (verify bad req ids 12).isSome then failAt "byte edit"
  if (verify bs req ids 2).isSome then failAt "shallow syntax check"
  for (bad,site,ticks) in [(request 2 0 true false false,1,2),(request 1 2 true true true,10,4)] do
    unless (verify bs bad ids 12).isSome do failAt "selector is a runtime operand"
    if (qualify bs bad ids 12).isSome then failAt "invalid dynamic index"
    let .rejected .bounds atSite time := HostReserve.Projected.entry bs bad
      | failAt "bounds control"
    unless site == atSite && ticks == time do failAt "bounds location"
  for (depth,site,ticks) in [(0,0,0),(1,2,3),(2,13,7)] do
    let shallow := {req with budget := ⟨14,depth⟩}
    if (qualify bs shallow ids 12).isSome then failAt "short depth"
    let .rejected .limit atSite time := HostReserve.Projected.entry bs shallow
      | failAt "depth limit"
    unless site == atSite && ticks == time do failAt "depth location"
  for cut in [{req with fuel := 15},{req with budget := ⟨13,3⟩}] do
    if (qualify bs cut ids 12).isSome then failAt "short run"
    let .rejected .limit .. := HostReserve.Projected.entry bs cut | failAt "run limit"
  let loop ← bytes op 9
  unless (verify loop req ids 12).isSome do failAt "recursive static check"
  if (qualify loop req ids 12).isSome then failAt "unbounded recursion"
  let .rejected .limit 13 11 := HostReserve.Projected.entry loop req | failAt "recursive depth"
  IO.println "Checked 32 dynamic projected loan paths with recursive reserve and exact returned owners."
  IO.println "Rejected 8 Core edits, 4 call tables, 2 byte edits, shallow search, 2 bounds errors and 6 resource limits."
