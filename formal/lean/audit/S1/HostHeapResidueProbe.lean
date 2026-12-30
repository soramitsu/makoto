import HostHeapResidueEntry
import HeapRecords

/-! A direct callee borrows a vector through two independent runtime
    projections. Check the selected element and all three siblings
    after restoring the loan to the caller's nested array. -/
open Makoto.S1 Schema Raw Full HostReserve.StaticBox Lap
set_option autoImplicit false
set_option maxRecDepth 8192

private def failAt {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private def span : Schema.Span := ⟨0,0,0⟩
private def word : Schema.Ty := .Int .I64
private def size : Schema.Ty := .Int .Usize
private def vec : Schema.Ty := .Vec word
private def row : Schema.Ty := .Array vec 2
private def board : Schema.Ty := .Array row 2
private def high : Nat := 18446744073709551615

private def helper (edit : Nat) : Func :=
  let types : List Schema.Ty := [vec,size,.Bool]
  let vars := types.zipIdx.map fun x => LocalDecl.mk (.Temp x.2) x.1 false false span
  let code : Block := [⟨HostReserve.kind 2 1 0 (.Copy 1),0,span⟩,
    ⟨.Return (some (.Copy (if edit == 1 then 1 else 2))),1,span⟩]
  ⟨⟨"residue","grow"⟩,true,false,false,false,[],[⟨0,.RefMut⟩,⟨1,.Value⟩],.Bool,vars,
    [],[],none,[],[.Alloc],some code,none,false,span⟩

private def caller (edit : Nat) : Func :=
  let types := [vec,vec,vec,vec,size,size,size,row,row,board,size,size,size,size,.Bool]
  let vars := types.zipIdx.map fun x =>
    LocalDecl.mk (.Temp x.2) x.1 false (x.2 == 9 || (x.2 == 13 && edit == 2)) span
  let selected : Schema.Place := ⟨9,[.Index 11,.Index (if edit == 3 then 12 else 13)]⟩
  let divisor := match edit with
    | 4 => "0" | 5 => "3" | 6 => "-1" | 7 => "18446744073709551616" | _ => "2"
  let first := if edit == 9 then BinOp.Div else .Rem
  let code : Block :=
    [⟨.Let 7 (.Array [.Move 0,.Move (if edit == 10 then 0 else 1)]),0,span⟩,
     ⟨.Let 8 (.Array [.Move 2,.Move 3]),1,span⟩,
     ⟨.Let 9 (.Array [.Move 7,.Move 8]),2,span⟩,
     ⟨.Let 10 (.Binary first (.Copy 4) (.Const (.Int divisor (if edit == 8 then .I64 else .Usize)))),3,span⟩,
     ⟨.BoundsCheck 11 (.Copy (if edit == 11 then 4 else 10)) ⟨9,[]⟩,4,span⟩,
     ⟨.Let 12 (.Binary .Rem (.Copy 5) (.Const (.Int (if edit == 12 then "3" else "2") .Usize))),5,span⟩,
     ⟨.BoundsCheck 13 (.Copy (if edit == 13 then 10 else 12)) ⟨9,[.Index 11]⟩,6,span⟩,
     ⟨.Call (some 14) (.Fn (if edit == 14 then 1 else 4)) [.Mut selected,.Value (.Copy 6)] [],7,span⟩,
     ⟨.Return (some (.Move 9)),8,span⟩]
  ⟨⟨"residue","outer"⟩,true,false,false,false,[],(List.range 7).map fun i => ⟨i,.Value⟩,
    board,vars,[],[],none,[],[.Alloc],some code,none,false,span⟩

private def bytes (ops : List Func) (edit : Nat) : IO (List UInt8) := do
  let p : Schema.Program :=
    ⟨"residue",["src/main.mkt"],[],[],[],[],ops ++ [caller edit,helper edit],[],some 3⟩
  let some (n,w) := Windows.CoreBytes.encode 512 (Schema.encode p) | failAt "encoding"
  return (List.range n).map fun j => (w >>> (8*j)).toUInt8

private def obs : HostBox.Obs := fun _ _ => []

private def item (i : Nat) (grown : Bool) : Full.Value :=
  .node (.vec (some (if grown then 81 else 77+i)) (if grown then 8 else 1))
    [number (20+i) .I64]

private def request (i j n : Nat) (take : Bool) : HostBox.Request obs :=
  let args := ((List.range 4).map (item · false)) ++ [number i .Usize,number j .Usize,number n .Usize]
  ⟨3,args,⟨11,2⟩,11,fun _ => take,17,(fun _ a => Host.fallback obs a.call a.initial),
    Effects.World.finite [],Calls.noInput⟩

private def limit (p : Schema.Program) (x : HostBox.Request obs) : IO Unit := do
  match HostReserve.enter p x with
  | .rejected .limit .. => pure ()
  | _ => failAt "resource limit"

private def test (bs : List UInt8) (p : Schema.Program) (f : Func)
    (i j n : Nat) (take : Bool) : IO Unit := do
  let req := request i j n take
  unless Nested.Residue.inputs p f req.args do failAt "valid input"
  let .success out := HostReserve.entry bs req | failAt s!"execution {i} {j} {n} {take}"
  let k := 2 * (i % 2) + j % 2
  let asked := n == 7
  let grow := asked && take
  let val (t : Nat) := item t (grow && t == k)
  let result := Full.Value.node .array [.node .array [val 0,val 1],.node .array [val 2,val 3]]
  let retired := if grow then [77+k] else []
  let slots := out.memory.host.calls.live.store.locals
  unless out.value == result && Calls.engine.books out.memory.host.calls == retired &&
      slots[11]? == some (number (i%2) .Usize) && slots[13]? == some (number (j%2) .Usize) &&
      slots[14]? == some (Full.bit (grow || n == 0)) && out.memory.host.calls.saved.isEmpty &&
      out.state.ticks == 11 && out.history.length == 11 && out.memory.next == 17 + asked.toNat do
    failAt s!"trace {i} {j} {n} {take}"
  for fuel in List.range 11 do limit p {req with fuel}
  for steps in List.range 11 do limit p {req with budget := ⟨steps,2⟩}
  for d in [0,1] do limit p {req with budget := ⟨11,d⟩}

def main : IO Unit := do
  let some ops := [.VecNew,.VecTryReserve,.BoxTryNew].mapM (Heap.Contracts.record word "i64")
    | failAt "allocator"
  let bs ← bytes ops 0
  let args := (request high 4 7 true).args
  let some (p,f) := Nested.Residue.verify bs 3 args [3,4] 5 24 | failAt "check"
  if Nested.Field.check p [3,4] 5 24 || Nested.Residue.check p [3] 5 24 ||
      Nested.Residue.check p [3,4] 5 1 then failAt "old rule, missing callee or exhausted scan"
  for (i,j) in [(0,0),(0,1),(1,0),(1,1),(high,4),(42,high)] do
    for n in [0,7,high] do
      for take in [true,false] do test bs p f i j n take
  for edit in List.range' 1 14 do
    let changed ← bytes ops edit
    unless (Raw.decodeAll changed).isSome do failAt s!"edited Core {edit}"
    if (Nested.Residue.verify changed 3 args [3,4] 5 24).isSome then failAt s!"edit {edit}"
  for bad in [bs.dropLast,bs ++ [10]] do
    if (Nested.Residue.verify bad 3 args [3,4] 5 24).isSome then failAt "byte edit"
  let unnamed := Full.Value.node (.vec none 1) [number 20 .I64]
  for bad in [args.dropLast,args.set 0 unnamed,args.set 0 (item 1 false),
      args.set 4 (number (-1) .Usize),args.set 5 (number 2 .I64)] do
    if (Nested.Residue.verify bs 3 bad [3,4] 5 24).isSome then failAt "argument edit"
  IO.println "Runtime projections, 36 decoded executions, 864 limits, all four cells and all sibling vectors checked."
  IO.println "Rejected 14 decoded edits, 2 byte edits, 5 malformed inputs and 2 incomplete scans. Prior literal rule refused the program."
