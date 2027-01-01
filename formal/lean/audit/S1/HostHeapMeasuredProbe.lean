import HostHeapMeasuredEntry
import HeapRecords

/-! Two nested dynamic indices. The inner length depends on the selected
    row of an owning ragged vector, the reserve edits only one element. -/
open Makoto.S1 Schema Raw Full HostReserve.StaticBox Lap
set_option autoImplicit false
set_option maxRecDepth 8192

private def failAt {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private def span : Schema.Span := ⟨0,0,0⟩
private def word : Schema.Ty := .Int .I64
private def size : Schema.Ty := .Int .Usize
private def vec : Schema.Ty := .Vec word
private def board : Schema.Ty := .Vec (.Vec vec)
private def high : Nat := 18446744073709551615

private def helper (edit : Nat) : Func :=
  let types : List Schema.Ty := [vec,size,.Bool]
  let vars := types.zipIdx.map fun x => LocalDecl.mk (.Temp x.2) x.1 false false span
  let code : Block := [⟨HostReserve.kind 2 1 0 (.Copy 1),0,span⟩,
    ⟨.Return (some (.Copy (if edit == 1 then 1 else 2))),1,span⟩]
  ⟨⟨"measured","reserve"⟩,true,false,false,false,[],[⟨0,.RefMut⟩,⟨1,.Value⟩],.Bool,vars,
    [],[],none,[],[.Alloc],some code,none,false,span⟩

private def caller (edit : Nat) : Func :=
  let types := [board,size,size,size,board,size,.Bool,size,size,.Bool,size,.Bool]
  let vars := types.zipIdx.map fun x =>
    LocalDecl.mk (.Temp x.2) x.1 false (x.2 == 4 || (x.2 == 7 && edit == 2)) span
  let root : Schema.Place := ⟨4,[]⟩
  let row : Schema.Place := ⟨4,[.Index 7]⟩
  let cell : Schema.Place := ⟨4,[.Index 7,.Index (if edit == 3 then 2 else 10)]⟩
  let ret : Stmt := ⟨.Return (some (.Move 4)),12,span⟩
  let call : StmtKind := .Call (some 11) (.Fn 4)
    [.Mut cell,.Value (.Copy (if edit == 4 then 9 else 3))] []
  let yes : Block :=
    [⟨.BoundsCheck 10 (.Copy (if edit == 5 then 1 else 2)) (if edit == 6 then root else row),8,span⟩,
     ⟨call,9,span⟩]
  let grow : Block := [
    ⟨.BoundsCheck 7 (.Copy (if edit == 7 then 2 else 1)) root,4,span⟩,
    ⟨.Let (if edit == 8 then 7 else 8) (.Len (if edit == 9 then root else row)),5,span⟩,
    ⟨.Let 9 (.Binary (if edit == 10 then .Le else .Lt) (.Copy 2)
      (.Copy (if edit == 11 then 5 else 8))),6,span⟩,
    ⟨.If (.Copy (if edit == 12 then 6 else 9)) (if edit == 13 then [ret] else yes)
      (if edit == 13 then yes else [ret]),7,span⟩]
  let code : Block := [
    ⟨.Let 4 (.Use (.Move 0)),0,span⟩,
    ⟨.Let 5 (.Len (if edit == 14 then ⟨0,[]⟩ else root)),1,span⟩,
    ⟨.Let 6 (.Binary (if edit == 15 then .Le else .Lt) (.Copy 1)
      (.Copy (if edit == 16 then 3 else 5))),2,span⟩,
    ⟨.If (.Copy 6) grow (if edit == 17 then [⟨call,11,span⟩] else [ret]),3,span⟩,
    ⟨.Return (some (.Move 4)),13,span⟩]
  ⟨⟨"measured","caller"⟩,true,false,false,false,[],(List.range 4).map fun i => ⟨i,.Value⟩,
    board,vars,[],[],none,[],[.Alloc],some code,none,false,span⟩

private def bytes (ops : List Func) (edit : Nat) : IO (List UInt8) := do
  let p : Schema.Program :=
    ⟨"measured",["src/main.mkt"],[],[],[],[],ops ++ [caller edit,helper edit],[],some 3⟩
  let some (n,w) := Windows.CoreBytes.encode 512 (Schema.encode p) | failAt "encoding"
  return (List.range n).map fun j => (w >>> (8*j)).toUInt8

private def obs : HostBox.Obs := fun _ _ => []

private def owner (i j : Nat) := 40 + i * 8 + j

private def matrix (ns : List Nat) (i j fresh : Nat) (grow : Bool) : Full.Value :=
  .node (.vec (some 30) (ns.length + 1)) <| ns.zipIdx.map fun (size,r) =>
    Full.Value.node (.vec (some (31+r)) (size+1)) <| (List.range size).map fun c =>
      let chosen := grow && r == i && c == j
      Full.Value.node (.vec (some (if chosen then fresh else owner r c)) (if chosen then 6 else 1))
        [number (owner r c) .I64]

private def request (ns : List Nat) (i j n : Nat) (take : Bool) : HostBox.Request obs :=
  let args := [matrix ns i j 0 false,number i .Usize,number j .Usize,number n .Usize]
  ⟨3,args,⟨32,2⟩,32,fun _ => take,19,(fun _ a => Host.fallback obs a.call a.initial),
    Effects.World.finite [],Calls.noInput⟩

private def limit (p : Schema.Program) (x : HostBox.Request obs) : IO Unit := do
  match HostReserve.enter p x with
  | .rejected .limit .. => pure ()
  | _ => failAt "resource limit"

private def test (bs : List UInt8) (p : Schema.Program) (f : Func)
    (ns : List Nat) (i j n : Nat) (take : Bool) : IO Nat := do
  let outer := decide (i < ns.length)
  let width := ns[i]?.getD 0
  let called := decide (j < width)
  let ticks := if called then 13 else if outer then 9 else 5
  let frames := if called then ticks+2 else ticks
  let depth := if called then 2 else 1
  let req := {request ns i j n take with budget := ⟨ticks,depth⟩, fuel := frames}
  unless Nested.Residue.inputs p f req.args do failAt "valid input"
  let .success out := HostReserve.entry bs req | failAt s!"execution {ns} {i} {j} {n} {take}"
  let asked := n == 5 && called
  let grow := asked && take
  let fresh := (req.args.flatMap Full.Value.owners).foldr Nat.max 0 + 1
  let result := matrix ns i j fresh grow
  let retired := if grow then [owner i j] else []
  let slots := out.memory.host.calls.live.store.locals
  unless out.value == result && Calls.engine.books out.memory.host.calls == retired &&
      slots[5]? == some (number ns.length .Usize) && slots[6]? == some (Full.bit outer) &&
      slots[7]? == some (if outer then number i .Usize else Full.empty) &&
      slots[8]? == some (if outer then number width .Usize else Full.empty) &&
      slots[9]? == some (if outer then Full.bit called else Full.empty) &&
      slots[10]? == some (if called then number j .Usize else Full.empty) &&
      out.memory.host.calls.saved.isEmpty && out.state.ticks == ticks &&
      out.history.length == frames && out.memory.next == 19 + asked.toNat &&
      out.memory.stock.length + grow.toNat == frames do
    failAt s!"trace {ns} {i} {j} {n} {take} ticks {out.state.ticks} frames {out.history.length}"
  for fuel in List.range frames do limit p {req with fuel}
  for steps in List.range ticks do limit p {req with budget := ⟨steps,depth⟩}
  for d in List.range depth do limit p {req with budget := ⟨ticks,d⟩}
  return frames+ticks+depth

def main : IO Unit := do
  let some ops := [.VecNew,.VecTryReserve,.BoxTryNew].mapM (Heap.Contracts.record word "i64")
    | failAt "allocator"
  let bs ← bytes ops 0
  let some (p,f) := Nested.Measured.verify bs 3 [3,4] 5 24 | failAt "check"
  if Nested.IndexGuard.check p [3,4] 5 24 || Nested.Measured.check p [3] 5 24 ||
      Nested.Measured.check p [3,4] 5 1 then failAt "old rule, missing callee or exhausted scan"
  let mut ran := 0
  let mut cuts := 0
  for ns in [[],[0],[1],[2,0,3],[0,5,1,2]] do
    for (i,j) in [(0,0),(0,1),(1,0),(1,4),(1,5),(2,2),(2,3),(3,1),(high,0),(2,high)] do
      for n in [0,5,high] do
        for take in [true,false] do
          cuts := cuts + (← test bs p f ns i j n take)
          ran := ran + 1
  for bad in [bs.dropLast,bs ++ [10]] do
    if (Nested.Measured.verify bad 3 [3,4] 5 24).isSome then failAt "byte edit"
  let args := (request [2,1] 0 0 5 true).args
  let alias := Full.Value.node (.vec (some 31) 2) (matrix [2,1] 0 0 0 false).children
  for bad in [args.dropLast,args.set 0 alias,args.set 1 (number (-1) .Usize)] do
    if Nested.Residue.inputs p f bad then failAt "argument edit"
  for edit in List.range' 1 17 do
    let changed ← bytes ops edit
    unless (Raw.decodeAll changed).isSome do failAt s!"edited Core {edit}"
    if (Nested.Measured.verify changed 3 [3,4] 5 24).isSome then failAt s!"edit {edit}"
  IO.println s!"Nested runtime lengths, {ran} decoded executions and {cuts} limits."
  IO.println "Rejected 17 decoded edits, 2 byte edits, 3 bad inputs and 2 incomplete scans."
