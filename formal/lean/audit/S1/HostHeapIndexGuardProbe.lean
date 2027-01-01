import HostHeapIndexGuardEntry
import HeapRecords

/-! Compare the original index against three. In-range values borrow
    that exact vector. Out-of-range values either return early or
    compute their own checked remainder before calling the helper. -/
open Makoto.S1 Schema Raw Full HostReserve.StaticBox Lap
set_option autoImplicit false
set_option maxRecDepth 8192

private def failAt {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private def span : Schema.Span := ⟨0,0,0⟩
private def word : Schema.Ty := .Int .I64
private def size : Schema.Ty := .Int .Usize
private def vec : Schema.Ty := .Vec word
private def board : Schema.Ty := .Array vec 3
private def high : Nat := 18446744073709551615

private def helper (edit : Nat) : Func :=
  let types : List Schema.Ty := [vec,size,.Bool]
  let vars := types.zipIdx.map fun x => LocalDecl.mk (.Temp x.2) x.1 false false span
  let code : Block := [⟨HostReserve.kind 2 1 0 (.Copy 1),0,span⟩,
    ⟨.Return (some (.Copy (if edit == 1 then 1 else 2))),1,span⟩]
  ⟨⟨"guarded","reserve"⟩,true,false,false,false,[],[⟨0,.RefMut⟩,⟨1,.Value⟩],.Bool,vars,
    [],[],none,[],[.Alloc],some code,none,false,span⟩

private def grow (dst src : Nat) : StmtKind :=
  .Call (some dst) (.Fn 4) [.Mut ⟨5,[.Index src]⟩,.Value (.Copy 4)] []

private def caller (edit : Nat) (wrap : Bool) : Func :=
  let types := [vec,vec,vec,size,size,board,Schema.Ty.Bool,size,.Bool,size,size,.Bool]
  let vars := types.zipIdx.map fun x =>
    LocalDecl.mk (.Temp x.2) x.1 false (x.2 == 5 || (x.2 == 7 && edit == 2)) span
  let op := if edit == 3 then BinOp.Le else .Lt
  let bound := match edit with
    | 4 => "4" | 5 => "-1" | 6 => "18446744073709551616" | 7 => "0" | _ => "3"
  let cond := if edit == 8 then 8 else 6
  let yes : Block :=
    [⟨.BoundsCheck 7 (.Copy (if edit == 9 then 4 else 3)) ⟨5,[]⟩,3,span⟩,
     ⟨grow 8 (if edit == 10 then 3 else 7),4,span⟩]
  let ret : Stmt := ⟨.Return (some (.Move 5)),8,span⟩
  let no : Block := if wrap then
    [⟨.Let 9 (.Binary .Rem (.Copy 3) (.Const (.Int (if edit == 11 then "4" else "3") .Usize))),5,span⟩,
     ⟨.BoundsCheck 10 (.Copy (if edit == 12 then 3 else 9)) ⟨5,[]⟩,6,span⟩,
     ⟨grow 11 (if edit == 13 then 7 else 10),7,span⟩]
    else [ret]
  let code : Block :=
    [⟨.Let 5 (.Array [.Move 0,.Move 1,.Move (if edit == 14 then 1 else 2)]),0,span⟩,
     ⟨.Let 6 (.Binary op (.Copy 3) (.Const (.Int bound (if edit == 15 then .I64 else .Usize)))),1,span⟩,
     ⟨.If (.Copy cond) (if edit == 16 then no else yes) (if edit == 16 then yes else no),2,span⟩,
     ⟨.Return (some (.Move 5)),9,span⟩]
  ⟨⟨"guarded","caller"⟩,true,false,false,false,[],(List.range 5).map fun i => ⟨i,.Value⟩,
    board,vars,[],[],none,[],[.Alloc],some code,none,false,span⟩

private def bytes (ops : List Func) (edit : Nat) (wrap : Bool) : IO (List UInt8) := do
  let p : Schema.Program :=
    ⟨"guarded",["src/main.mkt"],[],[],[],[],ops ++ [caller edit wrap,helper edit],[],some 3⟩
  let some (n,w) := Windows.CoreBytes.encode 512 (Schema.encode p) | failAt "encoding"
  return (List.range n).map fun j => (w >>> (8*j)).toUInt8

private def obs : HostBox.Obs := fun _ _ => []

private def item (i : Nat) (grown : Bool) : Full.Value :=
  .node (.vec (some (if grown then 33 else 30+i)) (if grown then 6 else 1))
    [number (90+i) .I64]

private def request (i n : Nat) (take : Bool) : HostBox.Request obs :=
  let args := ((List.range 3).map (item · false)) ++ [number i .Usize,number n .Usize]
  ⟨3,args,⟨32,2⟩,32,fun _ => take,19,(fun _ a => Host.fallback obs a.call a.initial),
    Effects.World.finite [],Calls.noInput⟩

private def limit (p : Schema.Program) (x : HostBox.Request obs) : IO Unit := do
  match HostReserve.enter p x with
  | .rejected .limit .. => pure ()
  | _ => failAt "resource limit"

private def test (bs : List UInt8) (p : Schema.Program) (f : Func)
    (wrap : Bool) (i n : Nat) (take : Bool) : IO Unit := do
  let inside := decide (i < 3)
  let called := inside || wrap
  let ticks := if inside then 8 else if wrap then 9 else 4
  let frames := if called then ticks+1 else ticks
  let depth := if called then 2 else 1
  let req := {request i n take with budget := ⟨ticks,depth⟩, fuel := frames}
  unless Nested.Residue.inputs p f req.args do failAt "valid input"
  let .success out := HostReserve.entry bs req | failAt s!"execution {wrap} {i} {n} {take}"
  let k := i % 3
  let asked := n == 5 && called
  let grow := asked && take
  let result := Full.Value.node .array ((List.range 3).map fun t => item t (grow && t == k))
  let retired := if grow then [30+k] else []
  let slots := out.memory.host.calls.live.store.locals
  unless out.value == result && Calls.engine.books out.memory.host.calls == retired &&
      slots[3]? == some (number i .Usize) && slots[6]? == some (Full.bit inside) &&
      slots[7]? == some (if inside then number i .Usize else Full.empty) &&
      slots[10]? == some (if !inside && wrap then number k .Usize else Full.empty) &&
      out.memory.host.calls.saved.isEmpty && out.state.ticks == ticks &&
      out.history.length == frames && out.memory.next == 19 + asked.toNat &&
      out.memory.stock.length + grow.toNat == frames do
    failAt s!"trace {wrap} {i} {n} {take}"
  for fuel in List.range frames do limit p {req with fuel}
  for steps in List.range ticks do limit p {req with budget := ⟨steps,depth⟩}
  for d in List.range depth do limit p {req with budget := ⟨ticks,d⟩}

def main : IO Unit := do
  let some ops := [.VecNew,.VecTryReserve,.BoxTryNew].mapM (Heap.Contracts.record word "i64")
    | failAt "allocator"
  for wrap in [false,true] do
    let bs ← bytes ops 0 wrap
    let some (p,f) := Nested.IndexGuard.verify bs 3 [3,4] 5 24 | failAt s!"check {wrap}"
    if Nested.Residue.check p [3,4] 5 24 || Nested.IndexGuard.check p [3] 5 24 ||
        Nested.IndexGuard.check p [3,4] 5 1 then failAt "old rule, missing callee or exhausted scan"
    for i in [0,1,2,3,4,high] do
      for n in [0,5,high] do
        for take in [true,false] do test bs p f wrap i n take
    for bad in [bs.dropLast,bs ++ [10]] do
      if (Nested.IndexGuard.verify bad 3 [3,4] 5 24).isSome then failAt "byte edit"
    let args := (request high 5 true).args
    for bad in [args.dropLast,args.set 0 (item 1 false),args.set 3 (number (-1) .Usize)] do
      if Nested.Residue.inputs p f bad then failAt "argument edit"
  for edit in List.range' 1 16 do
    let changed ← bytes ops edit true
    unless (Raw.decodeAll changed).isSome do failAt s!"edited Core {edit}"
    if (Nested.IndexGuard.verify changed 3 [3,4] 5 24).isSome then failAt s!"edit {edit}"
  IO.println "Runtime guard, 72 decoded executions and 1224 limits across direct, early-return and remainder paths."
  IO.println "Rejected 16 decoded edits, 4 byte edits, 6 bad inputs and 4 incomplete scans. Both programs exceeded the previous scan."
