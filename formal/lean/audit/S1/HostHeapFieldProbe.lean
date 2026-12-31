import HostHeapFieldSafety
import HeapRecords

/-! Two vectors inside a nested array. A callee receives just the
    selected element and returns its reservation result. Restoring the
    loan must update both ancestor arrays and leave the sibling intact. -/
open Makoto.S1 Schema Raw Full HostReserve.StaticBox Lap
set_option autoImplicit false
set_option maxRecDepth 8192

private def failureAt {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private def span : Schema.Span := ⟨0,0,0⟩
private def word : Schema.Ty := .Int .I64
private def vec : Schema.Ty := .Vec word
private def pair : Schema.Ty := .Array vec 2
private def matrix : Schema.Ty := .Array pair 1

private def helper (edit : Nat) : Func :=
  let types : List Schema.Ty := [vec,.Int .Usize,.Bool]
  let locals := types.zipIdx.map fun x => LocalDecl.mk (.Temp x.2) x.1 false false span
  let code : Block := [⟨HostReserve.kind 2 1 0 (.Copy 1),0,span⟩,
    ⟨.Return (some (.Copy (if edit == 1 then 1 else 2))),1,span⟩]
  ⟨⟨"field","grow"⟩,true,false,false,false,[],[⟨0,.RefMut⟩,⟨1,.Value⟩],.Bool,locals,
    [],[],none,[],[.Alloc],some code,none,false,span⟩

private def caller (edit : Nat) (replace : Bool) : Func :=
  let types : List Schema.Ty :=
    [vec,vec,.Int .Usize,pair,matrix,.Int .Usize,.Int .Usize,.Bool,.Int .Usize,.Option matrix,vec]
  let locals := types.zipIdx.map fun x =>
    LocalDecl.mk (.Temp x.2) x.1 false (x.2 == 4 || (edit == 2 && x.2 == 6)) span
  let row : Schema.Place := ⟨4,[.Index 5]⟩
  let one : Schema.Place := ⟨4,[.Index 5,.Index (if edit == 3 then 8 else 6)]⟩
  let idx : Schema.Operand := if edit == 4 then .Copy 2 else
    .Const (.Int (if edit == 5 then "2" else "1") .Usize)
  let initial : Block := [⟨.Let 3 (.Array [.Move 0,.Move (if edit == 6 then 0 else 1)]),0,span⟩,
    ⟨.Let 4 (.Repeat (.Move 3) (if edit == 7 then 2 else 1)),1,span⟩,
    ⟨.BoundsCheck 5 (.Const (.Int (if edit == 8 then "1" else "0") .Usize)) ⟨4,[]⟩,2,span⟩,
    ⟨.BoundsCheck 6 idx row,3,span⟩]
  let rewrite : Block := if !replace then [] else
    [⟨.Call (some 10) (.Fn 0) [] [],4,span⟩,⟨.Drop one,5,span⟩,
      ⟨.Assign (if edit == 11 then row else one) (.Move (if edit == 9 then 1 else 10)),6,span⟩]
  let code : Block := initial ++ rewrite ++
    [⟨.Call (some 7) (.Fn (if edit == 10 then 1 else 4)) [.Mut one,.Value (.Copy 2)] [],7,span⟩,
     ⟨.Let 8 (.Len (if edit == 12 then ⟨4,[.Index 6]⟩ else row)),8,span⟩,⟨.Let 9 (.Some (.Move 4)),9,span⟩,
     ⟨.Return (some (.Move 9)),10,span⟩]
  ⟨⟨"field","outer"⟩,true,false,false,false,[],[⟨0,.Value⟩,⟨1,.Value⟩,⟨2,.Value⟩],
    .Option matrix,locals,[],[],none,[],[.Alloc],some code,none,false,span⟩

private def program (ops : List Func) (edit : Nat) (replace : Bool) : Schema.Program :=
  ⟨"field",["src/main.mkt"],[],[],[],[],ops ++ [caller edit replace,helper edit],[],some 3⟩

private def bytes (p : Schema.Program) : IO (List UInt8) := do
  let some (n,w) := Windows.CoreBytes.encode 512 (Schema.encode p) | failureAt "encoding"
  return (List.range n).map fun j => (w >>> (8*j)).toUInt8

private def obs : HostBox.Obs := fun _ _ => []

private def left (id cap : Nat) := Full.Value.node (.vec (some id) cap) [number 31 .I64]
private def right (id cap : Nat) := Full.Value.node (.vec (some id) cap) [number 42 .I64,number 43 .I64]

private def request (n : Nat) (take : Bool) : HostBox.Request obs :=
  ⟨3,[left 40 2,right 80 4,number n .Usize],⟨128,2⟩,128,
    fun _ => take,17,(fun _ a => Host.fallback obs a.call a.initial),
    Effects.World.finite [],Calls.noInput⟩

private def limit (p : Schema.Program) (x : HostBox.Request obs) : IO Unit := do
  match HostReserve.enter p x with
  | .rejected .limit .. => pure ()
  | _ => failureAt "resource limit"

private def wrapped (v : Full.Value) :=
  Full.Value.node .some [.node .array [.node .array [left 40 2,v]]]

private def test (bs : List UInt8) (p : Schema.Program) (replace : Bool)
    (n : Nat) (take : Bool) : IO Unit := do
  let cost := if replace then 13 else 10
  let req := {request n take with fuel := cost, budget := ⟨cost,2⟩}
  let .success out := HostReserve.entry bs req | failureAt s!"execution {replace} {n} {take}"
  let asked := n == 23
  let grow := asked && take
  let before := if replace then Full.Value.node (.vec none 0) [] else right 80 4
  let after := if replace then Full.Value.node (.vec (some 81) 23) [] else right 81 25
  let returned := if grow then after else before
  let retired := if replace || grow then [80] else []
  unless out.value == wrapped returned && Calls.engine.books out.memory.host.calls == retired &&
      out.memory.host.calls.live.store.locals[8]? == some (number 2 .Usize) &&
      out.memory.host.calls.saved.isEmpty && out.memory.host.calls.room == 1 &&
      out.state.ticks == cost && out.history.length == cost &&
      out.memory.next == 17 + asked.toNat do
    failureAt s!"trace {replace} {n} {take}"
  for fuel in List.range cost do limit p {req with fuel}
  for k in List.range cost do limit p {req with budget := ⟨k,2⟩}
  for d in [0,1] do limit p {req with budget := ⟨cost,d⟩}

def main : IO Unit := do
  let some ops := [.VecNew,.VecTryReserve,.BoxTryNew].mapM (Heap.Contracts.record word "i64")
    | failureAt "allocator"
  for replace in [false,true] do
    let bs ← bytes (program ops 0 replace)
    let some (p,f) := Nested.Field.verify bs 3 [3,4] 5 24 | failureAt "check"
    if Nested.Borrow.check p [3,4] 5 24 || Nested.Field.check p [3] 5 24 ||
        Nested.Field.check p [3,4] 5 1 then failureAt "old rule, missing helper or exhausted scan"
    unless (HostReserve.StaticVec.arguments p f (request 23 true).args).isSome do
      failureAt "named external vectors"
    let unnamed := Full.Value.node (.vec none 2) [number 31 .I64]
    for bad in [unnamed,left 80 2] do
      if (HostReserve.StaticVec.arguments p f [bad,right 80 4,number 23 .Usize]).isSome then
        failureAt "missing or duplicate external name"
    for n in [0,23,18446744073709551615] do
      for grant in [true,false] do test bs p replace n grant
    for changed in [bs.dropLast,bs ++ [10]] do
      if (Nested.Field.verify changed 3 [3,4] 5 24).isSome then failureAt "byte edit"
  for edit in List.range' 1 12 do
    let changed ← bytes (program ops edit true)
    unless (Raw.decodeAll changed).isSome do failureAt s!"edited Core {edit}"
    if (Nested.Field.verify changed 3 [3,4] 5 24).isSome then failureAt s!"accepted edit {edit}"
  IO.println "Nested loans, 12 decoded runs and 300 resource limits. Checked both retained and replaced elements."
  IO.println "Rejected 12 decoded edits, 4 byte edits, 4 malformed inputs and 4 incomplete scans."
