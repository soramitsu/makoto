import HostProjectedRangeAdmit
import HeapRecords

/-! Decode two dynamic selectors into a nested array of vectors.
    The first chooses an exclusive loan. Its callee reserves and can
    pass the checked inner index on to a recursive retry. -/
open Makoto.S1 Schema Raw Full HostReserve.Projected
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

private def guardAt (i : Nat) (text : String) (lift : Bool) : Clause :=
  let slot : Spec := ⟨.Local i,usize,span⟩
  let arg : Spec := if lift then ⟨.Lift slot,.MathInt,span⟩ else slot
  ⟨⟨.Binary .Lt arg ⟨.Int text,arg.ty,span⟩,.Bool,span⟩,.Inline,span⟩

private def helper (edit : Nat) : Func :=
  let types : List Schema.Ty := [row,usize,usize,.Bool,usize,.Bool,.Bool]
  let locals := types.zipIdx.map fun x => LocalDecl.mk (.Temp x.2) x.1 false false span
  let call : Stmt := ⟨.Call (some 6) (.Fn 2)
    [.Mut ⟨0,[]⟩,.Value (.Copy (if edit == 6 then 2 else 4)),.Value (.Copy 2),
     .Value (.Const (.Bool false))] [],13,span⟩
  let body : Block := [⟨.BoundsCheck 4 (.Copy 1) ⟨0,[]⟩,10,span⟩,
    ⟨.Call (some 5) (.Fn 0) [.Mut ⟨0,[.Index 4]⟩,.Value (.Copy 2)] [],11,span⟩,
    ⟨.If (.Copy 3) [call] [],12,span⟩,⟨.Return (some (.Copy 5)),14,span⟩]
  ⟨⟨"dynamic","retry"⟩,true,false,false,false,[],
    [⟨0,.RefMut⟩,⟨1,.Value⟩,⟨2,.Value⟩,⟨3,.Value⟩],
    .Bool,locals,[],[],none,[],[.Alloc],some body,none,false,span⟩

private def caller (edit : Nat) : Func :=
  let types : List Schema.Ty := [matrix,usize,usize,usize,.Bool,matrix,usize,usize,.Bool,.Bool,.Bool]
  let locals := types.zipIdx.map fun x => LocalDecl.mk (.Temp x.2) x.1 false (x.2 == 5) span
  let one : Schema.Place := ⟨5,[.Index 6]⟩
  let body : Block := [⟨.Call (some 9) (.Fn 2)
    [.Mut one,.Value (.Copy 7),.Value (.Copy 3),.Value (.Copy 4)] [],4,span⟩,
    ⟨.If (.Copy 9) [] [flag 10 15 true],5,span⟩,flag 8 6 false]
  let reset : Block := if edit == 5 then [⟨.Let 7 (.Use (.Copy 3)),16,span⟩] else []
  let code : Block := [⟨.Let 5 (.Use (.Move 0)),0,span⟩,
    ⟨.BoundsCheck 6 (.Copy 1) ⟨5,[]⟩,1,span⟩,⟨.Let 7 (.Use (.Copy 2)),2,span⟩] ++ reset ++
    [flag 8 3 true,⟨.While [] (.Copy 8) [] [] body false,7,span⟩,
     ⟨.Return (some (.Move 5)),8,span⟩]
  let guard1 := guardAt 1 (if edit == 1 then "3" else "2") false
  let upper := if edit == 4 then "3" else if edit == 8 then "1" else "2"
  let guard2 := guardAt (if edit == 3 then 3 else 2) upper true
  let clauses := if edit == 2 then [guard1] else [guard1,guard2] ++
    (if edit == 7 then [⟨⟨.Bool false,.Bool,span⟩,.Inline,span⟩] else [])
  ⟨⟨"dynamic","outer"⟩,true,false,false,false,[],(List.range 5).map (⟨·,.Value⟩),
    matrix,locals,clauses,[],none,[],[.Alloc],some code,none,false,span⟩

private def bytes (op : Func) (edit : Nat) : IO (List UInt8) := do
  let p : Schema.Program :=
    ⟨"dynamic",["src/main.mkt"],[],[],[],[],[op,caller edit,helper edit],[],some 1⟩
  let some (n,w) := Windows.CoreBytes.encode 512 (Schema.encode p) | failAt "encoding"
  return (List.range n).map fun j => (w >>> (8*j)).toUInt8

private def obs : HostBox.Obs := fun _ _ => []
private def array (picked : Nat) (grow : Bool) : Full.Value :=
  let cell := fun id =>
    Full.Value.node (if grow && id == picked then .vec (some 71) 24 else .vec (some id) 2)
      [number id .I64]
  .node .array [.node .array [cell 40,cell 50],.node .array [cell 60,cell 70]]

private def request (r i j n : Nat) (retry first second : Bool) : HostBox.Request obs :=
  ⟨1,[array 0 false,number i .Usize,number j .Usize,number n .Usize,bit retry],⟨r,r+1⟩,r,
    fun k => if k == 17 then first else second,17,(fun _ a => Host.fallback obs a.call a.initial),
    Effects.World.finite [],Calls.noInput⟩

def main : IO Unit := do
  let some op := Heap.Contracts.record word "i64" .VecTryReserve | failAt "missing intrinsic"
  let bs ← bytes op 0
  let some (_,_,_,r) := Ranges.verify bs 1 ids 12 36 | failAt "no dynamic price"
  unless r == 30 do failAt s!"unexpected price {r}"
  if (Controls.check bs 1 ids 12 r).isSome then failAt "literal-only control"
  for i in [0,1] do
    for j in [0,1] do
      let picked := 40 + 20*i + 10*j
      unless (Ranges.qualify bs (request r i j 23 true true true) ids 12 r).isSome do
        failAt "valid entry"
      for n in [0,1,23,18446744073709551615] do
        for retry in [false,true] do
          for first in [false,true] do
            for second in [false,true] do
              let req := request r i j n retry first second
              let .success out := HostReserve.Projected.entry bs req | failAt "execution"
              let grow := n == 23 && (first || (retry && second))
              let draws := if n != 23 then 0 else if retry && !first then 2 else 1
              unless out.value == array picked grow &&
                  Calls.engine.books out.memory.host.calls == (if grow then [picked] else []) &&
                  out.memory.next == 17 + draws && decide (out.history.length ≤ r) do failAt "ownership"
  for (i,j,site,time) in [(2,1,1,2),(0,2,10,8),(1,18446744073709551615,10,8)] do
    let bad := request r i j 23 true true true
    if (Ranges.qualify bs bad ids 12 r).isSome then failAt "out-of-range argument"
    let .rejected .bounds loc tick := HostReserve.Projected.entry bs bad | failAt "index fault"
    unless loc == site && tick == time do failAt s!"selector location {loc} {tick}"
  for edit in [1,2,3,4,5,6] do
    let bad ← bytes op edit
    let some (_,root,_,cost) := Controls.measure bad 1 ids 12 36 | failAt s!"lost rank {edit}"
    if (Ranges.verify bad 1 ids 12 36).isSome then failAt s!"accepted edit {edit}"
    let i := if edit == 1 then 2 else 1
    let j := if edit > 1 && edit < 5 then 2 else 1
    let n := if edit == 3 then 1 else 23
    let req := request cost i j n true true false
    unless Ranges.acceptsInputs root req.args do failAt s!"counterexample violates contract {edit}"
    let .rejected .bounds loc tick := HostReserve.Projected.entry bad req
      | failAt s!"edit {edit} did not fail bounds"
    let site := if edit == 1 then 1 else 10
    let time := if edit == 1 then 2 else if edit == 5 then 9 else if edit == 6 then 12 else 8
    unless loc == site && tick == time do failAt s!"edit {edit} failed at {loc} {tick}"
  let extra ← bytes op 7
  let tighter ← bytes op 8
  let ok := request r 1 0 23 true false true
  let upper := request r 1 1 23 true false true
  unless (Ranges.verify extra 1 ids 12 r).isSome do failAt "external clause"
  unless (Ranges.qualify tighter ok ids 12 r).isSome do failAt "tight bound"
  if (Ranges.qualify extra ok ids 12 r).isSome ||
      (Ranges.qualify tighter upper ids 12 r).isSome then failAt "contract admission"
  for bad in [bs.dropLast,bs ++ [10]] do
    if (Ranges.verify bad 1 ids 12 r).isSome then failAt "byte edit"
  let duplicate := {ok with args := ok.args.set 1 (array 0 false)}
  for bad in [duplicate,{ok with fuel := r-1},{ok with budget := ⟨r-1,r+1⟩},
      {ok with budget := ⟨r,r⟩}] do
    if (Ranges.qualify bs bad ids 12 r).isSome then failAt "missing execution premise"
  IO.println s!"Checked 128 dynamic subscript paths, exact owners and rank {r}."
  IO.println "Rejected 6 faulty Core edits, 3 bad indices, 2 contract violations, 2 byte edits and 4 invalid requests."
