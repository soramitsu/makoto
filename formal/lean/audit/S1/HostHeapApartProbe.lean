import HostHeapAcyclicNamed
import HeapRecords

/-! A helper reserves two different vectors from the same dynamic row.
    The caller tests both checked tickets and calls only on separation.
    Each successful allocation gets the next fresh identity in order. -/
open Makoto.S1 Schema Raw Full HostReserve.StaticBox Lap
set_option autoImplicit false
set_option maxRecDepth 8192

private def failAt {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private def span : Schema.Span := ⟨0,0,0⟩
private def word : Schema.Ty := .Int .I64
private def size : Schema.Ty := .Int .Usize
private def vec : Schema.Ty := .Vec word
private def board : Schema.Ty := .Vec vec
private def high : Nat := 18446744073709551615

private def helper (edit : Nat) : Func :=
  let types : List Schema.Ty := [vec,vec,size,.Bool,.Bool]
  let vars := types.zipIdx.map fun x => LocalDecl.mk (.Temp x.2) x.1 false false span
  let code : Block := [⟨HostReserve.kind 3 1 0 (.Copy 2),0,span⟩,
    ⟨HostReserve.kind 4 1 1 (.Copy 2),1,span⟩,
    ⟨.Return (some (.Copy (if edit == 1 then 2 else 4))),2,span⟩]
  ⟨⟨"apart","reserve"⟩,true,false,false,false,[],
    [⟨0,.RefMut⟩,⟨1,if edit == 2 then .Ref else .RefMut⟩,⟨2,.Value⟩],
    .Bool,vars,[],[],none,[],[.Alloc],some code,none,false,span⟩

private def caller (edit : Nat) (op : BinOp) : Func :=
  let types := [board,size,size,size,board,size,.Bool,size,size,.Bool,size,.Bool,.Bool]
  let vars := types.zipIdx.map fun x =>
    LocalDecl.mk (.Temp x.2) x.1 false (x.2 == 4 || (x.2 == 7 && edit == 3)) span
  let root : Schema.Place := ⟨4,[]⟩
  let a : Schema.Place := ⟨4,[.Index (if edit == 4 then 1 else 7)]⟩
  let b : Schema.Place := ⟨4,[.Index (if edit == 5 then 7 else 10)]⟩
  let ret : Stmt := ⟨.Return (some (.Move 4)),12,span⟩
  let call : StmtKind := .Call (some 12) (.Fn 4)
    [.Mut a,.Mut b,.Value (.Copy (if edit == 6 then 9 else 3))] []
  let run : Block := [⟨call,11,span⟩]
  let guarded : Block := [
    ⟨.BoundsCheck 10 (.Copy (if edit == 7 then 1 else 2)) root,8,span⟩,
    ⟨.Let (if edit == 8 then 7 else 11) (.Binary op
      (.Copy (if edit == 9 then 1 else 10)) (.Copy (if edit == 10 then 2 else 7))),9,span⟩,
    ⟨.If (.Copy (if edit == 11 then 6 else 11))
       (if edit == 12 then [ret] else run) (if edit == 12 then run else [ret]),10,span⟩]
  let first : Block := [
    ⟨.BoundsCheck 7 (.Copy 1) root,4,span⟩,
    ⟨.Let 8 (.Len root),5,span⟩,
    ⟨.Let 9 (.Binary (if edit == 13 then .Le else .Lt) (.Copy 2) (.Copy 8)),6,span⟩,
    ⟨.If (.Copy 9) guarded (if edit == 14 then run else [ret]),7,span⟩]
  let code : Block := [
    ⟨.Let 4 (.Use (.Move 0)),0,span⟩,
    ⟨.Let 5 (.Len root),1,span⟩,
    ⟨.Let 6 (.Binary .Lt (.Copy 1) (.Copy 5)),2,span⟩,
    ⟨.If (.Copy 6) first [ret],3,span⟩,
    ⟨.Return (some (.Move 4)),13,span⟩]
  ⟨⟨"apart","caller"⟩,true,false,false,false,[],(List.range 4).map fun i => ⟨i,.Value⟩,
    board,vars,[],[],none,[],[.Alloc],some code,none,false,span⟩

private def bytes (ops : List Func) (edit : Nat) (op : BinOp) : IO (List UInt8) := do
  let sizeArg : Schema.Spec := ⟨.Local 1,size,span⟩
  let falsePost : Clause := ⟨⟨.Binary .Ne sizeArg sizeArg,.Bool,span⟩,.Inline,span⟩
  let target := if edit == 15 then {caller 0 op with ensures := [falsePost]} else caller edit op
  let p : Schema.Program :=
    ⟨"apart",["src/main.mkt"],[],[],[],[],ops ++ [target,helper edit],[],some 3⟩
  let some (n,w) := Windows.CoreBytes.encode 512 (Schema.encode p) | failAt "encoding"
  return (List.range n).map fun j => (w >>> (8*j)).toUInt8

private def obs : HostBox.Obs := fun _ _ => []

private def row (width i j : Nat) (first second : Bool) : Full.Value :=
  .node (.vec (some 30) (width+1)) <| (List.range width).map fun r =>
    let tag := if r == i && first then 40+width else
               if r == j && second then 40+width+first.toNat else 40+r
    let cap := if tag == 40+r then 1 else 6
    Full.Value.node (.vec (some tag) cap) [number (40+r) .I64]

private def request (w i j n : Nat) (a b : Bool) : HostBox.Request obs :=
  let args := [row w i j false false,number i .Usize,number j .Usize,number n .Usize]
  ⟨3,args,⟨32,2⟩,32,(fun k => if k == 19 then a else b),19,
    (fun _ t => Host.fallback obs t.call t.initial),Effects.World.finite [],Calls.noInput⟩

private def limit (p : Schema.Program) (x : HostBox.Request obs) : IO Unit := do
  match HostReserve.enter p x with
  | .rejected .limit .. => pure ()
  | _ => failAt "resource limit"

private def test (bs : List UInt8) (p : Schema.Program) (f : Func) (op : BinOp)
    (w i j n cap : Nat) (a b : Bool) : IO Nat := do
  let compare := if op == .Ne then i != j else if op == .Lt then decide (j < i) else decide (j > i)
  let hit := decide (i < w ∧ j < w)
  let called := hit && compare
  let ticks := if called then 16 else if hit then 12 else if i < w then 9 else 5
  let frames := if called then ticks+3 else ticks
  let depth := if called then 2 else 1
  let req := {request w i j n a b with budget := ⟨ticks,depth⟩, fuel := frames}
  unless Nested.Residue.inputs p f req.args do failAt "valid input"
  let .success out := HostReserve.entry bs req | failAt s!"execution {w} {i} {j} {n} {a} {b}"
  let asked := n == 5 && called
  let left := asked && a
  let right := asked && b
  let dead := (if right then [40+j] else []) ++ (if left then [40+i] else [])
  let slots := out.memory.host.calls.live.store.locals
  unless out.value == row w i j left right && Calls.engine.books out.memory.host.calls == dead &&
      slots[7]? == some (if i < w then number i .Usize else Full.empty) &&
      slots[10]? == some (if hit then number j .Usize else Full.empty) &&
      slots[11]? == some (if hit then Full.bit compare else Full.empty) &&
      slots[12]? == some (if called then Full.bit (n == 0 || right) else Full.empty) &&
      out.memory.host.calls.saved.isEmpty && out.state.ticks == ticks &&
      out.history.length == frames && out.memory.next == 19 + 2 * asked.toNat &&
      out.memory.stock.length + left.toNat + right.toNat == frames do
    failAt s!"trace {w} {i} {j} {n} {a} {b} at {out.state.ticks} ticks, {out.history.length} frames"
  let paid := {req with budget := Nested.Acyclic.budget cap, fuel := cap+1}
  let .success other := HostReserve.entry bs paid | failAt "costed execution"
  let stock := List.range' (if w == 0 then 31 else 40+w) (cap+1)
  let grants := left.toNat + right.toNat
  let seen := (row w i j false false).owners ++ stock.take grants
  unless other.value == out.value && Calls.engine.books other.memory.host.calls == dead &&
      other.memory.host.calls.live.store.locals == slots && other.memory.host.calls.saved.isEmpty &&
      other.state.ticks == ticks && other.history.length == frames &&
      other.memory.next == out.memory.next && other.memory.stock == stock.drop grants &&
      (other.value.owners ++ dead).mergeSort == seen.mergeSort do
    failAt "costed trace"
  for fuel in List.range frames do limit p {req with fuel}
  for steps in List.range ticks do limit p {req with budget := ⟨steps,depth⟩}
  for d in List.range depth do limit p {req with budget := ⟨ticks,d⟩}
  return frames+ticks+depth

def main : IO Unit := do
  let some ops := [.VecNew,.VecTryReserve,.BoxTryNew].mapM (Heap.Contracts.record word "i64")
    | failAt "allocator"
  let mut ran := 0
  let mut cuts := 0
  for op in [BinOp.Ne,.Lt,.Gt] do
    let bs ← bytes ops 0 op
    let some (p,f) := Nested.Apart.verify bs 3 [3,4] 5 24 | failAt "check"
    if Nested.Acyclic.signature p f || (Nested.Acyclic.verify bs [3,4] 5 24).isSome then
      failAt "vector signature"
    if Nested.Measured.check p [3,4] 5 24 || Nested.Apart.check p [3] 5 24 ||
        Nested.Apart.check p [3,4] 5 1 then failAt "old rule, missing callee or exhausted scan"
    for (w,i,j) in [(0,0,0),(1,0,0),(2,0,1),(2,1,0),(4,2,2),(4,0,high),(4,high,1),(5,4,1)] do
      for n in [0,5,high] do
        let args := (request w i j n false false).args
        let some (_,_,cap) := Nested.Acyclic.verifyNamed bs 3 args [3,4] 5 24
          | failAt "named entry"
        unless cap == 21 do failAt s!"control cost {cap}"
        for a in [true,false] do
          for b in [true,false] do
            cuts := cuts + (← test bs p f op w i j n cap a b)
            ran := ran + 1
    let args := (request 2 0 1 5 true true).args
    for bad in [bs.dropLast,bs ++ [10]] do
      if (Nested.Apart.verify bad 3 [3,4] 5 24).isSome then failAt "byte edit"
      if (Nested.Acyclic.verifyNamed bad 3 args [3,4] 5 24).isSome then failAt "named byte edit"
    let alias := Full.Value.node (.vec (some 40) 2) (row 2 0 1 false false).children
    for bad in [args.dropLast,args.set 0 alias,args.set 1 (number (-1) .Usize)] do
      if Nested.Residue.inputs p f bad then failAt "argument edit"
      if (Nested.Acyclic.verifyNamed bs 3 bad [3,4] 5 24).isSome then failAt "named argument edit"
    for child in [Full.Value.node (.vec none 1) [number 40 .I64],Full.Value.node (.vec (some 40) 0) []] do
      let bad := Full.Value.node (.vec (some 30) 3) ((row 2 0 1 false false).children.set 0 child)
      unless fits p false 64 board bad && bad.live do failAt "malformed naming control"
      if (Nested.Acyclic.verifyNamed bs 3 (args.set 0 bad) [3,4] 5 24).isSome then
        failAt "bad nested backing"
    let changed ← bytes ops 15 op
    unless (Nested.Apart.verify changed 3 [3,4] 5 24).isSome do failAt "unrelated scan failure"
    if (Nested.Acyclic.verifyNamed changed 3 args [3,4] 5 24).isSome then failAt "false promise"
  let mutations : List (Nat × BinOp) :=
    (List.range' 1 14).map (fun i => (i,BinOp.Ne)) ++ [(0,BinOp.Le),(0,BinOp.Eq),(0,BinOp.Ge)]
  for (edit,op) in mutations do
    let changed ← bytes ops edit op
    unless (Raw.decodeAll changed).isSome do failAt s!"edited Core {edit}"
    if (Nested.Apart.verify changed 3 [3,4] 5 24).isSome then failAt s!"edit {edit}"
    let args := (request 2 0 1 5 true true).args
    if (Nested.Acyclic.verifyNamed changed 3 args [3,4] 5 24).isSome then failAt s!"named edit {edit}"
  IO.println s!"Simultaneous loans, {ran} decoded executions and {cuts} limits under all four grant pairs."
  IO.println "Rejected 17 decoded edits, 6 byte edits, 9 bad inputs and 6 incomplete scans."
  IO.println s!"Named entries, {ran} executions at cost 21. Rejected 6 bad backings and 3 false promises."
