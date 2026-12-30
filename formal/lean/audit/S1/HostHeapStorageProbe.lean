import HostHeapStorageSafety
import HeapRecords

/-! Decoded allocator controls. Two independent vectors are repeatedly
    reserved across option switches, a loop and both kinds of jump. -/
open Makoto.S1 Schema Raw Full HostReserve.StaticBox Lap
set_option autoImplicit false
set_option maxRecDepth 8192

private def failureAt {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private def span : Schema.Span := ⟨0,0,0⟩
private def word : Schema.Ty := .Int .I64
private def vec : Schema.Ty := .Vec word
private def dropAt (slot site : Nat) : Stmt := ⟨.Drop ⟨slot,[]⟩,site,span⟩
private def flag (b : Bool) (i : Nat) : Stmt := ⟨.Let 9 (.Use (.Const (.Bool b))),i,span⟩
private def reserve (dst j i : Nat) (o : Schema.Operand) : Stmt :=
  ⟨HostReserve.kind dst 1 j o,i,span⟩

private def worker (edit : Nat) : Func :=
  let types : List Schema.Ty :=
    [word,.Int .Usize,vec,vec,vec,.Bool,.Bool,.Option (.Box word),.Box word,.Bool]
  let locals := types.zipIdx.map fun x =>
    LocalDecl.mk (.Temp x.2) x.1 false (x.2 == 3 || (x.2 == 4 && edit != 1)) span
  let create := fun i => Stmt.mk (.Call (some 2) (.Fn 0) [] []) i span
  let move := fun j i => Stmt.mk (.Let j (.Use (.Move 2))) i span
  let start := [create 0,move 3 1,create 2,move (if edit == 2 then 3 else 4) 3,
    reserve 5 3 4 (.Const (.Int "2" (if edit == 3 then .I64 else .Usize))),reserve 6 4 5 (.Const (.Int "5" .Usize))]
  let head : Block := [⟨.Call (some 7) (.Fn 2) [.Value (.Copy 0)] [],7,span⟩,
    ⟨.Switch (.Move 7)
      [⟨.Bind 1 [some 8],[dropAt 8 9,flag true 10]⟩,⟨.None,(if edit == 4 then [dropAt 3 20] else []) ++ [flag false 11]⟩],8,span⟩]
  let body : Block := [reserve (if edit == 5 then 3 else 5) 3 12 (.Copy 1),
    reserve 6 (if edit == 6 then 2 else 4) 13 (.Copy (if edit == 7 then 0 else 1)),
    ⟨.If (.Copy 5) [⟨.Continue (if edit == 8 then 1 else 0),15,span⟩] [⟨.Break (if edit == 9 then 1 else 0),16,span⟩],14,span⟩]
  let code := start ++ [⟨.While head (.Copy 9) [] [] body false,6,span⟩,dropAt (if edit == 10 then 4 else 3) 17,
    ⟨.Return (some (.Move 4)),18,span⟩]
  ⟨⟨"storage","grow"⟩,true,false,false,false,[],[⟨0,.Value⟩,⟨1,.Value⟩],vec,locals,
    [],[],none,[],[.Alloc],some code,none,false,span⟩

private def program (ops : List Func) (edit : Nat) : Schema.Program :=
  ⟨"storage",["src/main.mkt"],[],[],[],[],ops ++ [worker edit],[],some 3⟩

private def bytes (p : Schema.Program) : IO (List UInt8) := do
  let some (n,w) := Windows.CoreBytes.encode 512 (Schema.encode p) | failureAt "encoding"
  return (List.range n).map fun j => (w >>> (8*j)).toUInt8

private def obs : HostBox.Obs := fun _ _ => []

private def request (n : Nat) (draws : List Bool) (ticks moves : Nat) : HostBox.Request obs :=
  ⟨3,[number 7 .I64,number n .Usize],⟨ticks,1⟩,moves,
    fun i => draws[i-17]?.getD false,17,(fun _ a => Host.fallback obs a.call a.initial),
    Effects.World.finite [],Calls.noInput⟩

private def limit (p : Schema.Program) (x : HostBox.Request obs) : IO Unit := do
  match HostReserve.enter p x with
  | .rejected .limit .. => pure ()
  | _ => failureAt "resource limit"

private def trial (p : Schema.Program) (amount ticks moves : Nat) (draws : List Bool)
    (id : Option Nat) (cap : Nat) : IO Unit := do
  let req := request amount draws ticks moves
  let issued := (draws.filter (· == true)).length
  let .success out := HostReserve.enter p req | failureAt "execution"
  let ids := out.value.owners ++ Calls.engine.books out.memory.host.calls
  unless out.value == Full.Value.node (.vec id cap) [] && out.state.ticks == ticks &&
      out.history.length == moves && out.memory.next == 17+draws.length &&
      ids.mergeSort == List.range' 1 issued do
    failureAt s!"trace {amount}/{ticks}/{moves}/{draws} {out.state.ticks} {out.history.length} {ids}"
  for short in [{req with budget := ⟨ticks,0⟩},{req with budget := ⟨ticks-1,1⟩},
      {req with fuel := moves-1},{req with fuel := 0}] do
    limit p short

private def exercise (p : Schema.Program) (a b : Bool) : IO Unit := do
  let start := [a,b]
  let issued := (start.filter id).length
  let old := if b then some issued else none
  let cap := if b then 5 else 0
  trial p 18446744073709551615 18 21 (start ++ [true]) old cap
  for right in [true,false] do
    trial p 23 18 21 (start ++ [true,false,right]) (if right then some (issued+2) else old)
      (if right then 23 else cap)
  for n in List.range' 1 10 do
    let ticks := 13+9*n
    let moves := 16+12*n
    trial p 0 ticks moves (start ++ List.replicate n true ++ [false]) old cap
    for right in [true,false] do
      let repeatDraws := (List.replicate (n-1) [false,true]).flatten
      let plans := start ++ [true,true] ++ repeatDraws ++ [right,false]
      trial p 23 ticks moves plans (if right then some (issued+n+2) else old)
        (if right then 23 else cap)

def main : IO Unit := do
  let some ops := [.VecNew,.VecTryReserve,.BoxTryNew].mapM (Heap.Contracts.record word "i64")
    | failureAt "allocator"
  let bs ← bytes (program ops 0)
  let some (p,f) := Nested.Storage.verify bs 3 6 32 | failureAt "decoded check"
  for i in List.range' 1 10 do
    let changed ← bytes (program ops i)
    unless (Raw.decodeAll changed).isSome do failureAt s!"edited Core {i}"
    if (Nested.Storage.verify changed 3 6 32).isSome then failureAt s!"accepted edit {i}"
  for altered in [bs.dropLast,bs ++ [10]] do
    if (Nested.Storage.verify altered 3 6 32).isSome then failureAt "accepted byte edit"
  if (Nested.Storage.inspect p f 0 32).isSome || (Nested.Storage.inspect p f 6 1).isSome then
    failureAt "exhausted search"
  for a in [false,true] do
    for b in [false,true] do exercise p a b
  let draws := [true,true,true,true] ++ (List.replicate 9 [false,true]).flatten ++ [true,false]
  let req := request 23 draws 103 136
  let .success out := HostReserve.entry bs req | failureAt "decoded entry"
  unless out.value == Full.Value.node (.vec (some 14) 23) [] && out.memory.next == 41 &&
      out.state.ticks == 103 && out.history.length == 136 do failureAt "decoded history"
  for fuel in List.range 136 do limit p {req with fuel}
  IO.println "Two live vectors, 132 exact runs, 664 resource limits, 10 body edits, 2 byte edits and 2 exhausted searches."
  IO.println "Decoded result grew to 23 with name 14 after 24 draws, 103 ticks and 136 transitions."
