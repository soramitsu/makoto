import HostHeapLayerSafety
import HeapRecords

/-! A loop calls an allocating loop via a relay. A fourth frame
    obtains a box. When granted, the box crosses every return before
    the outer loop consumes it. Check actual draws, ownership, tick
    and transition counts against an independent closed formula. -/
open Makoto.S1 Schema Raw Full HostReserve.StaticBox Lap
set_option autoImplicit false
set_option maxRecDepth 8192

private def failureAt {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private def span : Schema.Span := ⟨0,0,0⟩
private def word : Schema.Ty := .Int .I64
private def result : Schema.Ty := .Option (.Box word)
private def callAt (id site : Nat) (slot : Nat := 1) : Stmt :=
  ⟨.Call (some slot) (.Fn id) [.Value (.Copy 0)] [],site,span⟩
private def dropAt (slot site : Nat) : Stmt := ⟨.Drop ⟨slot,[]⟩,site,span⟩

private def procedure (name : String) (types : List Schema.Ty) (ret : Schema.Ty) (body : Block) :
    Func :=
  let locals := types.zipIdx.map fun x => LocalDecl.mk (.Temp x.2) x.1 false false span
  ⟨⟨"lap",name⟩,true,false,false,false,[],[⟨0,.Value⟩],ret,locals,
    [],[],none,[],[.Alloc],some body,none,false,span⟩

private def helper := procedure "request" [word,result] result
  [callAt 0 0,⟨.Return (some (.Move 1)),1,span⟩]

private def spare (i : Nat) : Block := [callAt 1 i 2,dropAt 2 (i+1)]
private def flag (b : Bool) (site : Nat) : Stmt :=
  ⟨.Let 4 (.Use (.Const (.Bool b))),site,span⟩
private def choose (i : Nat) (yes no : Block) : Block :=
  [callAt 1 i 2,⟨.Switch (.Move 2)
    [⟨.Bind 1 [some 3],dropAt 3 (i+2)::yes⟩,⟨.None,no⟩],i+1,span⟩]
private def testBlock (i : Nat) : Block := choose i [flag true (i+3)] [flag false (i+4)]

private def loopAt (i : Nat) (head body : Block) (q : Schema.Operand := .Copy 4) : Stmt :=
  ⟨.While head q [] [] body false,i,span⟩
private def inner (i : Nat) (edit : Nat := 0) : Stmt :=
  let h := testBlock (i+1)
  let b := match edit with
    | 2 => [callAt 1 (i+6) 2]
    | 3 => [callAt 99 (i+6) 2]
    | 4 => [⟨.Continue 0,i+6,span⟩]
    | _ => spare (i+6)
  loopAt i h b (if edit == 5 then .Copy 0 else if edit == 1 then .Copy 99 else .Copy 4)

private def worker (edit : Nat := 0) (child : Nat := 1) :=
  procedure "work" [word,.Bool,result,.Box word,.Bool] result
    [inner 0 edit,callAt child 8 2,⟨.Return (some (.Move 2)),9,span⟩]

private def relay (child : Nat := 2) := procedure "relay" [word,result] result
  [callAt child 0,⟨.Return (some (.Move 1)),1,span⟩]

private def root : Func :=
  let head := [callAt 3 1 2,⟨.Switch (.Move 2)
    [⟨.Bind 1 [some 3],[dropAt 3 3,flag true 4]⟩,⟨.None,[flag false 5]⟩],2,span⟩]
  procedure "drive" [word,.Bool,result,.Box word,.Bool] .Bool
    [loopAt 0 head (spare 6),⟨.Return (some (.Copy 4)),8,span⟩]

private def program (primitive callee proxy : Func) : Schema.Program :=
  ⟨"lap",["src/main.mkt"],[],[],[],[],[primitive,helper,callee,proxy,root],[],some 4⟩

private def bytes (p : Schema.Program) : IO (List UInt8) := do
  let some (n,w) := Windows.CoreBytes.encode 512 (Schema.encode p) | failureAt "encoding"
  return (List.range n).map fun j => (w >>> (8*j)).toUInt8

private def obs : HostBox.Obs := fun _ _ => []

structure Trace where
  ticks : Nat
  moves : Nat
  draws : List Bool

private def Trace.add (a b : Trace) : Trace :=
  ⟨a.ticks+b.ticks,a.moves+b.moves,a.draws++b.draws⟩
private def spin (n : Nat) : Trace :=
  let stream := (List.range n).flatMap fun i => [true,i%2 == 0]
  ⟨7+11*n,10+16*n,stream ++ [false]⟩

private def planned (rounds : Nat) (side : Bool) : Trace :=
  let paid := (List.range rounds).foldl (fun t i =>
    (t.add (spin (i%4))).add ⟨15,20,[true,side]⟩) (Trace.mk 0 0 [])
  (paid.add (spin 2)).add ⟨12,15,[false]⟩

private def request (t : Trace) : HostBox.Request obs :=
  ⟨4,[number 7 .I64],⟨t.ticks,4⟩,t.moves,
    fun i => t.draws[i-17]?.getD true,17,(fun _ a => Host.fallback obs a.call a.initial),
    Effects.World.finite [],Calls.noInput⟩

private def controls (alloc : Func) (p : Schema.Program) (f : Func) : IO Unit := do
  for edit in [1,2,3,4,5] do
    let changed := program alloc (worker edit) (relay 2)
    if (Nested.Layer.check changed 5 24 4 f).isSome then failureAt s!"accepted worker edit {edit}"
  for changed in [program alloc (worker 0) (relay 3),program alloc (worker 0 3) (relay 2)] do
    if (Nested.Layer.check changed 5 24 6 f).isSome then failureAt "accepted cycle"
  if (Nested.Layer.check p 5 24 3 f).isSome || (Nested.Layer.check p 0 24 4 f).isSome ||
      (Nested.Layer.check p 5 1 4 f).isSome || (Nested.check p f 12 5 24).isSome then
    failureAt "unexpected search or prior check"
  IO.println "Refused five inner edits, two cycles and three exhausted searches. The earlier scanner refused the caller."

private def exercise (p : Schema.Program) (n : Nat) (side : Bool) : IO Unit := do
  let t := planned n side
  let req := request t
  let issued := (t.draws.filter id).length
  match HostReserve.enter p req with
  | .success out =>
    let ids := out.value.owners ++ Calls.engine.books out.memory.host.calls
    unless out.value == bit false && out.state.ticks == t.ticks &&
        out.history.length == t.moves && out.memory.next == 17+t.draws.length &&
        ids.mergeSort == List.range' 1 issued do
      failureAt s!"unexpected completion {n}/{side}"
  | .rejected .. => failureAt s!"rejected {n}/{side}"
  for short in [{req with budget := ⟨t.ticks,0⟩},{req with budget := ⟨t.ticks,1⟩},
      {req with budget := ⟨t.ticks,2⟩},{req with budget := ⟨t.ticks,3⟩},
      {req with budget := ⟨t.ticks-1,4⟩},{req with fuel := t.moves-1},
      {req with fuel := 0},{req with fuel := 2},{req with fuel := 3},{req with fuel := 4},
      {req with fuel := 5},{req with oracle := fun _ => true}] do
    match HostReserve.enter p short with
    | .rejected .limit .. => pure ()
    | _ => failureAt s!"expected limit {n}/{side}"

def main : IO Unit := do
  let some alloc := Heap.Contracts.record word "i64" .BoxTryNew | failureAt "allocator"
  let bs ← bytes (program alloc (worker 0) (relay 2))
  let some (p,f,a) := Nested.Layer.verify bs 4 4 5 24 | failureAt "decoded check"
  if (Nested.Layer.verify (bs ++ [10]) 4 4 5 24).isSome then failureAt "trailing byte"
  if (Nested.Layer.verify (bs.dropLast) 4 4 5 24).isSome then failureAt "truncation"
  unless a.depth == 3 && a.work 10 == 1261 do failureAt "changed checked bound"
  controls alloc p f
  for n in List.range 10 do
    for side in [false,true] do exercise p n side
  match HostReserve.entry bs (request (planned 9 true)) with
  | .success out =>
    unless out.value == bit false && out.history.length == 519 && out.state.ticks == 371 &&
        out.memory.next == 74 do failureAt "decoded result"
  | .rejected .. => failureAt "decoded execution"
  IO.println "20 exact runs and 240 cutoffs. Decoded Core completed 371 ticks, 519 transitions and 57 draws. Trailing and truncated bytes refused."
