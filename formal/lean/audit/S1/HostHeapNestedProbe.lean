import HostHeapNestedSafety
import HeapRecords

/-! Serialize a synthetic Core function with a direct allocating
    helper. The outer loop has inner loops in its head, conditional
    and payload-binding switch. Compute expected charges and draws
    independently, including successful and refused allocations. -/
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

private def root (headEdit armEdit switchEdit : Nat) : Func :=
  let h := [inner 3 headEdit] ++ testBlock 11
  let choice : Stmt := ⟨.If (.Copy 1) [inner 17 armEdit] (spare 25),16,span⟩
  let b := choice::choose 27 [inner 30 switchEdit] (spare 38)
  let code := spare 0 ++ [loopAt 2 h b] ++ spare 40 ++
    [⟨.Return (some (.Copy 4)),42,span⟩]
  {procedure "nested" [word,.Bool,result,.Box word,.Bool] .Bool code with
    params := [⟨0,.Value⟩,⟨1,.Value⟩]}

private def program (primitive child caller : Func) : Schema.Program :=
  ⟨"lap",["src/main.mkt"],[],[],[],[],[primitive,child,caller],[],some 2⟩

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
private def extra (ticks moves : Nat) : Trace := ⟨ticks,moves,[]⟩
private def unused (grant : Bool) : Trace := ⟨4,4,[grant]⟩
private def spin (n : Nat) : Trace :=
  let stream := (List.range n).flatMap fun i => [true,i%2 == 0]
  ⟨7+11*n,10+16*n,stream ++ [false]⟩

private def planned (rounds : Nat) (side : Bool) : Trace :=
  let opening := (unused false).add (extra 1 1)
  let roundsDone := (List.range rounds).foldl (fun paid i =>
    let testBlock := (spin (i%3)).add ⟨6,7,[true]⟩
    let arm := (extra 1 2).add (if side then spin (i%4) else unused true)
    let pick := if i%2 == 0 then (Trace.mk 5 6 [true]).add (spin (i%5))
      else (Trace.mk 4 5 [false]).add (unused false)
    ((((paid.add (extra 1 5)).add testBlock).add arm).add pick)) opening
  let exit := ((extra 1 3).add (spin 2)).add ⟨5,6,[false]⟩
  ((roundsDone.add exit).add (unused true)).add (extra 1 1)

private def request (side : Bool) (t : Trace) : HostBox.Request obs :=
  ⟨2,[number 7 .I64,bit side],⟨t.ticks,2⟩,t.moves,
    fun i => t.draws[i-17]?.getD true,17,(fun _ a => Host.fallback obs a.call a.initial),
    Effects.World.finite [],Calls.noInput⟩

private def controls (alloc : Func) (p : Schema.Program) (f : Func) : IO Unit := do
  for edit in [1,2,3,4,5] do
    for revised in [root edit 0 0,root 0 edit 0,root 0 0 edit] do
      if (Nested.check (program alloc helper revised) revised 12 5 24).isSome then
        failureAt s!"accepted inner-loop change {edit}"
  if (Nested.check p f 0 5 24).isSome || (Nested.check p f 12 0 24).isSome ||
      (Nested.check p f 12 5 1).isSome || (Lap.check p f 12 5).isSome then
    failureAt "unexpected search or prior check"
  IO.println "Refused 15 nested edits and three exhausted searches. The previous loop scanner refused the body."

private def exercise (p : Schema.Program) (n : Nat) (side : Bool) : IO Unit := do
  let t := planned n side
  let req := request side t
  let issued := (t.draws.filter id).length
  match HostReserve.enter p req with
  | .success out =>
    let ids := out.value.owners ++ Calls.engine.books out.memory.host.calls
    unless out.value == bit false && out.state.ticks == t.ticks &&
        out.history.length == t.moves && out.memory.next == 17+t.draws.length &&
        ids.mergeSort == List.range' 1 issued do failureAt s!"unexpected completion {n}/{side}"
  | .rejected .. => failureAt s!"rejected {n}/{side}"
  for short in [{req with budget := ⟨t.ticks,0⟩},{req with budget := ⟨t.ticks,1⟩},
      {req with budget := ⟨t.ticks-1,2⟩},{req with fuel := t.moves-1},
      {req with fuel := 0},{req with oracle := fun _ => true}] do
    match HostReserve.enter p short with
    | .rejected .limit .. => pure ()
    | _ => failureAt s!"expected limit {n}/{side}"

def main : IO Unit := do
  let some alloc := Heap.Contracts.record word "i64" .BoxTryNew | failureAt "allocator"
  let bs ← bytes (program alloc helper (root 0 0 0))
  let some (p,f,a) := Nested.verify bs 2 12 5 24 | failureAt "decoded check"
  if (Nested.verify (bs ++ [10]) 2 12 5 24).isSome then failureAt "trailing byte"
  unless a.depth == 1 && a.work 10 == 3469 do failureAt "changed checked bound"
  controls alloc p f
  for n in List.range 10 do
    for side in [false,true] do exercise p n side
  match HostReserve.entry bs (request true (planned 9 true)) with
  | .success out =>
    unless out.value == bit false && out.history.length == 979 && out.state.ticks == 676 &&
        out.memory.next == 132 do failureAt "decoded result"
  | .rejected .. => failureAt "decoded execution"
  IO.println "20 exact runs and 120 cutoffs. Decoded Core completed 676 ticks, 979 transitions and 115 draws. Trailing byte refused."
