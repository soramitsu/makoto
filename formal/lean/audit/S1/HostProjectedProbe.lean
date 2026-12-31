import HostProjectedAll
import HeapRecords

/-! Decode actual Core, select either child by a scalar argument,
    reserve in place and check the returned owner tree and heap cursor. -/
open Makoto.S1 Schema Raw Full HostReserve.Projected
set_option autoImplicit false
set_option maxRecDepth 8192

private def failAt {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private def span : Schema.Span := ⟨0,0,0⟩
private def word : Schema.Ty := .Int .I64
private def vec : Schema.Ty := .Vec word
private def maxWord : Nat := 18446744073709551615

private def caller (dynamic twice : Bool) (edit : Nat) : Func :=
  let container := if dynamic then Schema.Ty.Vec vec else .Array vec 2
  let types : List Schema.Ty := [container,.Int .Usize,.Int .Usize,container,.Int .Usize,.Bool,.Int .Usize]
  let locals := types.zipIdx.map fun x => LocalDecl.mk (.Temp x.2) x.1 false
    (x.2 == 3 && edit != 1) span
  let one : Schema.Place := ⟨if edit == 2 then 0 else 3,[.Index (if edit == 3 then 1 else 4)]⟩
  let arg := if edit == 4 then Schema.Arg.Shared one else .Mut one
  let reserve := StmtKind.Call (some (if edit == 5 then 4 else 5)) (.Fn (if edit == 6 then 1 else 0))
    [arg,.Value (.Copy (if edit == 7 then 3 else 2))] []
  let prepare : Block := [⟨.Let 3 (.Use (.Move 0)),0,span⟩,
    ⟨.BoundsCheck 4 (.Copy 1) ⟨3,[]⟩,1,span⟩]
  let stale : Block := if edit != 8 then [] else [⟨.Let 4 (.Use (.Copy 2)),2,span⟩]
  let again : Block := if twice then [⟨reserve,3,span⟩] else []
  let inner : Block := if edit == 11 then [⟨.BoundsCheck 6 (.Copy 1) one,5,span⟩] else []
  let code : Block := prepare ++ stale ++ [⟨reserve,2,span⟩] ++ inner ++ again ++
    [⟨.Return (some (.Move (if edit == 9 then 0 else 3))),4,span⟩]
  ⟨⟨"projected","grow"⟩,true,false,false,false,[],[⟨0,.Value⟩,⟨1,.Value⟩,⟨2,.Value⟩],
    container,locals,[],[],none,[],if edit == 10 then [] else [.Alloc],some code,none,false,span⟩

private def bytes (op : Func) (dynamic twice : Bool) (edit : Nat) : IO (List UInt8) := do
  let p : Schema.Program :=
    ⟨"projected",["src/main.mkt"],[],[],[],[],[op,caller dynamic twice edit],[],some 1⟩
  let some (n,w) := Windows.CoreBytes.encode 512 (Schema.encode p) | failAt "encoding"
  return (List.range n).map fun j => (w >>> (8*j)).toUInt8

private def obs : HostBox.Obs := fun _ _ => []
private def child (id cap : Nat) (value : Int) : Full.Value :=
  .node (.vec (some id) cap) [number value .I64]
private def pair (dynamic : Bool) (l r : Full.Value) : Full.Value :=
  .node (if dynamic then .vec (some 90) 2 else .array) [l,r]

private def request (dynamic twice : Bool) (i n : Nat) (grant : Bool) : HostBox.Request obs :=
  let size := if twice then 5 else 4
  ⟨1,[pair dynamic (child 40 2 11) (child 80 2 22),number i .Usize,number n .Usize],⟨size,1⟩,size,
    fun j => j == 17 && grant,17,(fun _ a => Host.fallback obs a.call a.initial),
    Effects.World.finite [],Calls.noInput⟩

private def test (bs : List UInt8) (dynamic twice : Bool) (i n : Nat) (grant : Bool) : IO Unit := do
  let req := request dynamic twice i n grant
  let desc := s!"dynamic={dynamic} twice={twice} i={i} n={n} grant={grant}"
  let some (_,_,cost) := qualify bs req | failAt s!"input check {desc}"
  unless cost == req.fuel do failAt "length"
  let .success out := entry bs req | failAt s!"execution {desc}"
  let asked := n == 2 || n == 23
  let grow := asked && grant
  let fresh := if dynamic then 91 else 81
  let cap := if n == 2 then 4 else 24
  let l := if grow && i == 0 then child fresh cap 11 else child 40 2 11
  let r := if grow && i == 1 then child fresh cap 22 else child 80 2 22
  let retired := if grow then [if i == 0 then 40 else 80] else []
  let draws := if twice && asked && !grant then 2 else asked.toNat
  unless out.value == pair dynamic l r && Calls.engine.books out.memory.host.calls == retired &&
      out.memory.host.calls.live.store.locals[5]? == some (bit (n < 2 || grow)) &&
      out.memory.host.calls.saved.isEmpty && out.memory.stock.length + grow.toNat == req.fuel &&
      out.state.ticks == req.fuel && out.history.length == req.fuel &&
      out.memory.next == 17 + draws do failAt s!"result {desc}"

private def shortage (bs : List UInt8) (req : HostBox.Request obs) : IO Unit := do
  if (qualify bs req).isSome then failAt "accepted short budget"
  let .rejected .limit .. := entry bs req | failAt "missing limit"

private def selected (op : Func) (dynamic : Bool) : IO Unit := do
  let bs ← bytes op dynamic true 11
  unless (verify bs 1).isSome do failAt "inner check"
  for grant in [true,false] do
    let req := {request dynamic true 0 23 grant with budget := ⟨6,1⟩,fuel := 6}
    unless (qualify bs req).isSome do failAt "selected element"
    let .success out := entry bs req | failAt "covered grant"
    unless out.state.ticks == 6 do failAt "inner cost"
    let bad := {req with args := (request dynamic true 1 23 grant).args}
    if (qualify bs bad).isSome then failAt "capacity mistaken for length"
    let .rejected .bounds 5 4 := entry bs bad | failAt "inner index failure"

def main : IO Unit := do
  let some op := Heap.Contracts.record word "i64" .VecTryReserve | failAt "missing intrinsic"
  for dynamic in [false,true] do
    selected op dynamic
    for twice in [false,true] do
      let bs ← bytes op dynamic twice 0
      let some (p,f) := verify bs 1 | failAt s!"scan {dynamic} {twice}"
      let req := request dynamic twice 1 23 true
      unless (HostReserve.StaticVec.arguments p f req.args).isSome do failAt "arguments"
      let .rejected .invalid 2 3 := HostReserve.entry bs req | failAt "old whole-local restriction"
      let unnamed := Full.Value.node (.vec none 2) [number 11 .I64]
      for v in [unnamed,child 80 2 11] do
        let bad := {req with args := [pair dynamic v (child 80 2 22),number 1 .Usize,number 23 .Usize]}
        if (qualify bs bad).isSome then failAt "missing or duplicate owner"
      for cut in List.range req.fuel do
        shortage bs {req with fuel := cut}
        shortage bs {req with budget := ⟨cut,1⟩}
      shortage bs {req with budget := ⟨req.fuel,0⟩}
      for i in [0,1] do
        for n in [0,1,2,23,maxWord] do
          for grant in [false,true] do test bs dynamic twice i n grant
      for i in [2,maxWord] do
        let bad := request dynamic twice i 0 false
        if (qualify bs bad).isSome then failAt "accepted bad selector"
        let .rejected .bounds 1 2 := entry bs bad
          | failAt "out-of-range selector"
      for bad in [bs.dropLast,bs ++ [10]] do
        if (verify bad 1).isSome then failAt "byte edit"
    for edit in List.range' 1 10 do
      let changed ← bytes op dynamic false edit
      unless (Raw.decodeAll changed).isSome do failAt s!"edited Core {edit}"
      if (verify changed 1).isSome then failAt s!"accepted edit {edit}"
  IO.println "Checked 84 decoded projected reservation runs, 12 genuine bounds faults and 40 resource limits."
  IO.println "Rejected 20 Core edits, 8 byte edits and 8 missing or duplicate owner inputs."
