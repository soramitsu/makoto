import HostHeapEarlySafety
import HostHeapReentrantCheck
import HeapRecords

/-! Serialized Core with early returns from a loop head, a
    recursive body holding a box, and both final arms of an if.
    Only the head arm that falls through initializes the guard. -/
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

private def ret (slot site : Nat) : Stmt := ⟨.Return (some (.Move slot)),site,span⟩

private def worker (edit : Nat) : Func :=
  let fall := if edit == 1 then [] else [flag true 4]
  let earlyOut := [callAt 1 5 5,ret (if edit == 2 then 2 else 5) 6]
  let h := choose 1 fall earlyOut ++ choose 7 [] [flag false 10]
  let target := if edit == 3 then 99 else 2
  let recur : Stmt := ⟨.Call (some 5) (.Fn target)
    [.Value (.Copy 0),.Value (.Copy 1)] [],13,span⟩
  let nested := [recur,
    dropAt (if edit == 4 then 5 else 3) 14,ret (if edit == 5 then 3 else 5) 15]
  let more := if edit == 6 then [ret 2 16] else spare 16
  let body := [callAt 1 11 2,⟨.Switch (.Move 2)
    [⟨.Bind 1 [some 3],nested⟩,⟨.None,more⟩],12,span⟩]
  let loop : Stmt := ⟨.While h (.Copy 4) [] [] body false,0,span⟩
  let yes := [callAt 1 19 5,ret (if edit == 7 then 99 else 5) 20]
  let no := if edit == 8 then [] else [callAt 1 21 2,ret (if edit == 9 then 4 else 2) 22]
  let final : Stmt := ⟨.If (.Copy 1) yes no,18,span⟩
  let suffix := if edit == 10 then [ret 5 23] else []
  let base := procedure "turn" [word,.Bool,result,.Box word,.Bool,result] result
    (loop::final::suffix)
  {base with params := [⟨0,.Value⟩,⟨1,.Value⟩]}

private def program (alloc : Func) (edit : Nat) : Schema.Program :=
  ⟨"lap",["src/main.mkt"],[],[],[],[],[alloc,helper,worker edit],[],some 2⟩

private def bytes (p : Schema.Program) : IO (List UInt8) := do
  let some (n,w) := Windows.CoreBytes.encode 512 (Schema.encode p) | failureAt "encoding"
  return (List.range n).map fun j => (w >>> (8*j)).toUInt8

private def obs : HostBox.Obs := fun _ _ => []

structure Trace where
  ticks : Nat
  moves : Nat
  draws : List Bool

private def planned (n : Nat) (early grant : Bool) : Trace :=
  let one := [true,true,false,grant]
  let rounds := ((List.range n).map fun i => i%3).sum + 2
  let levels := (List.range n).flatMap fun i =>
    (List.replicate (i%3) one).flatten ++ [true,true,true]
  let endAt := if early then [false,grant] else [true,false,grant]
  ⟨20*n+20*rounds+(if early then 10 else 18),24*n+27*rounds+(if early then 10 else 22),
    levels ++ one ++ one ++ endAt⟩

private def request (n : Nat) (side : Bool) (t : Trace) : HostBox.Request obs :=
  ⟨2,[number 7 .I64,bit side],⟨t.ticks,n+2⟩,t.moves,
    fun i => t.draws[i-17]?.getD true,17,(fun _ a => Host.fallback obs a.call a.initial),
    Effects.World.finite [],Calls.noInput⟩

private def limit (p : Schema.Program) (x : HostBox.Request obs) : IO Unit := do
  match HostReserve.enter p x with
  | .rejected .limit .. => pure ()
  | _ => failureAt s!"expected limit with fuel {x.fuel}"

private def exercise (p : Schema.Program) (n : Nat) (early grant : Bool) : IO Unit := do
  let t := planned n early grant
  let req := request n grant t
  let issued := (t.draws.filter id).length
  match HostReserve.enter p req with
  | .success out =>
    let ids := out.value.owners ++ Calls.engine.books out.memory.host.calls
    unless out.value.owners == (if grant then [issued] else []) && out.state.ticks == t.ticks &&
        out.history.length == t.moves && out.memory.next == 17+t.draws.length &&
        ids.mergeSort == List.range' 1 issued do
      failureAt s!"unexpected completion {n}/{early}/{grant}"
  | .rejected .. => failureAt s!"rejected {n}/{early}/{grant}"
  for short in [{req with budget := ⟨t.ticks,0⟩},{req with budget := ⟨t.ticks,n+1⟩},
      {req with budget := ⟨t.ticks-1,n+2⟩},{req with fuel := t.moves-1},
      {req with fuel := 0},{req with fuel := 4},{req with oracle := fun _ => true},
      {req with oracle := fun i => (i-17)%4 < 2}] do
    limit p short
  if n == 2 && grant then
    for fuel in List.range t.moves do limit p {req with fuel}

def main : IO Unit := do
  let some alloc := Heap.Contracts.record word "i64" .BoxTryNew | failureAt "allocator"
  let bs ← bytes (program alloc 0)
  let ids := [2,1]
  let some (p,_) := Nested.Early.verify bs 2 ids 5 24 | failureAt "decoded check"
  if Nested.Reentrant.check p ids 5 24 then failureAt "earlier scanner accepted early returns"
  for edit in List.range' 1 10 do
    if Nested.Early.check (program alloc edit) ids 5 24 then
      failureAt s!"accepted body change {edit}"
  if (Nested.Early.verify (bs ++ [10]) 2 ids 5 24).isSome ||
      (Nested.Early.verify bs.dropLast 2 ids 5 24).isSome then failureAt "changed bytes"
  if Nested.Early.check p ids 0 24 || Nested.Early.check p ids 5 1 ||
      Nested.Early.check p [2] 5 24 then failureAt "exhausted search or missing target"
  for n in List.range 10 do
    for early in [false,true] do
      for grant in [false,true] do exercise p n early grant
  match HostReserve.entry bs (request 9 true (planned 9 true true)) with
  | .success out =>
    unless out.history.length == 523 && out.state.ticks == 410 && out.memory.next == 90 do
      failureAt "decoded result"
  | .rejected .. => failureAt "decoded execution"
  IO.println "40 exact runs and 610 cutoffs including every shorter fuel for 139 and 151 transitions."
  IO.println "Decoded Core completed 410 ticks, 523 transitions and 73 draws. Refused ten body edits, two byte edits, two exhausted searches and a missing target."
