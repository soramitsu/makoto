import HostHeapUnwindSafety
import HeapRecords

/-! Two nested loops in a recursive allocating function. Both jumps
    occur locally and across the inner loop, including outward jumps
    from its head. Charges and draws are computed by route. -/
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

private def choose (i : Nat) (yes no : Block) : Block :=
  [callAt 1 i 2,⟨.Switch (.Move 2)
    [⟨.Bind 1 [some 3],dropAt 3 (i+2)::yes⟩,⟨.None,no⟩],i+1,span⟩]

private def jump (stop : Bool) (depth site : Nat) : Stmt :=
  ⟨if stop then .Break depth else .Continue depth,site,span⟩

private def loopAt (site : Nat) (head body : Block) : Stmt :=
  ⟨.While head (.Const (.Bool true)) [] [] body false,site,span⟩

private def worker (edit : Nat) (wrap : Bool) : Func :=
  let out := if wrap then 2 else 1
  let headExit := jump true (if edit == 1 then 0 else if edit == 3 then out+1 else out) 6
  let headNext := jump false (if edit == 2 then 0 else out) 7
  let head := choose 2 [] [⟨.If (.Copy 1) [headExit] [headNext],5,span⟩]
  let route := fun stop depth site bad lose =>
    let before := if edit == lose then [dropAt 0 27] else []
    let after := if edit == 10 && bad == 4 then [dropAt 0 28] else []
    before ++ [jump stop (if edit == bad then out+1 else depth) site] ++ after
  let near := choose 11 (route false 0 14 4 11) (route true 0 15 5 13)
  let far := choose 16 (route false out 19 6 12) (route true out 20 7 14)
  let inner := loopAt 1 head (choose 8 near far)
  let wrapped := if wrap then loopAt 30 [] [inner,jump true 0 31] else inner
  let recur : Stmt := ⟨.Call (some 2) (.Fn (if edit == 9 then 99 else 2))
    [.Value (.Copy 0),.Value (.Const (.Bool false))] [],22,span⟩
  let select : Stmt := ⟨.If (.Copy 1) [recur] [callAt 1 23 2],21,span⟩
  let outer := loopAt 0 [] [wrapped,select,dropAt 2 24,jump false (if edit == 8 then 1 else 0) 25]
  let base := procedure "turn" [word,.Bool,result,.Box word] result
    [outer,callAt 1 26 2,⟨.Return (some (.Move 2)),29,span⟩]
  {base with params := [⟨0,.Value⟩,⟨1,.Value⟩]}

private def program (alloc : Func) (edit : Nat) (wrap : Bool := false) : Schema.Program :=
  ⟨"lap",["src/main.mkt"],[],[],[],[],[alloc,helper,worker edit wrap],[],some 2⟩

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

private def child (grant : Bool) : Trace :=
  ⟨72,88,[false,true,true,true,true,true,false,grant,true,false,false,!grant]⟩

private def planned (n : Nat) (side grant : Bool) : Trace :=
  let initial := Trace.mk 1 1 []
  let calling := if side then (Trace.mk 4 5 []).add (child grant) else ⟨6,7,[grant]⟩
  let through := (List.range n).foldl (fun t i =>
    let hops := i%3
    let again := (List.replicate hops [true,true,true]).flatten
    let leave := Trace.mk (18+17*hops) (23+20*hops) (again ++ [true,true,false])
    ((t.add leave).add calling).add ⟨18,23,[true,false,true]⟩) initial
  let stop := if side then Trace.mk 9 11 [false] else ⟨26,33,[false,true,false,false]⟩
  (through.add stop).add ⟨4,4,[grant]⟩

private def request (n : Nat) (side : Bool) (t : Trace) : HostBox.Request obs :=
  let depth := if side && n > 0 then 3 else 2
  ⟨2,[number 7 .I64,bit side],⟨t.ticks,depth⟩,t.moves,
    fun i => t.draws[i-17]?.getD true,17,(fun _ a => Host.fallback obs a.call a.initial),
    Effects.World.finite [],Calls.noInput⟩

private def limit (p : Schema.Program) (x : HostBox.Request obs) : IO Unit := do
  match HostReserve.enter p x with
  | .rejected .limit .. => pure ()
  | _ => failureAt s!"expected limit with fuel {x.fuel}"

private def exercise (p : Schema.Program) (n : Nat) (side grant : Bool) : IO Unit := do
  let t := planned n side grant
  let req := request n side t
  let depth := req.budget.depth
  let issued := (t.draws.filter id).length
  match HostReserve.enter p req with
  | .success out =>
    let ids := out.value.owners ++ Calls.engine.books out.memory.host.calls
    unless out.value.owners == (if grant then [issued] else []) && out.state.ticks == t.ticks &&
        out.history.length == t.moves && out.memory.next == 17+t.draws.length &&
        ids.mergeSort == List.range' 1 issued do
      failureAt s!"unexpected completion {n}/{side}/{grant} {out.state.ticks} {out.history.length} {out.memory.next}"
  | .rejected .. => failureAt s!"rejected {n}/{side}/{grant}"
  for short in [{req with budget := ⟨t.ticks,0⟩},{req with budget := ⟨t.ticks,depth-1⟩},
      {req with budget := ⟨t.ticks-1,depth⟩},{req with fuel := t.moves-1},
      {req with fuel := 0},{req with fuel := 4},{req with oracle := fun _ => true},
      {req with oracle := fun i => (i-17)%3 != 1}] do
    limit p short
  if n == 1 && grant then
    unless t.moves == (if side then 155 else 91) do failureAt "changed full cutoff range"
    for fuel in List.range t.moves do limit p {req with fuel}

private def twoLevels (alloc : Func) : IO Unit := do
  let bs ← bytes (program alloc 0 true)
  let some (p,_) := Nested.Unwind.verify bs 2 [1,2] 5 24 | failureAt "two outer levels"
  for edit in [3,6,7] do
    if Nested.Unwind.check (program alloc edit true) [1,2] 5 24 then
      failureAt "accepted jump past two outer levels"
  for side in [false,true] do
    let t := planned 1 side true
    let t := {t with ticks := if side then 140 else 82, moves := if side then 181 else 108}
    let req := request 1 side t
    match HostReserve.enter p req with
    | .success out =>
      let issued := (t.draws.filter id).length
      unless out.value.owners == [issued] && out.history.length == t.moves &&
          out.state.ticks == t.ticks && out.memory.next == 17+t.draws.length do
        failureAt "wrong target after crossing two loops"
    | .rejected .. => failureAt "two-level run"
    limit p {req with fuel := t.moves-1}
    limit p {req with budget := ⟨t.ticks-1,req.budget.depth⟩}

def main : IO Unit := do
  let some alloc := Heap.Contracts.record word "i64" .BoxTryNew | failureAt "allocator"
  twoLevels alloc
  let bs ← bytes (program alloc 0)
  let ids := [2,1]
  let some (p,_) := Nested.Unwind.verify bs 2 ids 5 24 | failureAt "decoded check"
  if Nested.Early.check p ids 5 24 then failureAt "earlier scanner accepted jumps"
  for edit in List.range' 1 14 do
    if Nested.Unwind.check (program alloc edit) ids 5 24 then
      failureAt s!"accepted body change {edit}"
  if (Nested.Unwind.verify (bs ++ [10]) 2 ids 5 24).isSome ||
      (Nested.Unwind.verify bs.dropLast 2 ids 5 24).isSome then failureAt "changed bytes"
  if Nested.Unwind.check p ids 0 24 || Nested.Unwind.check p ids 5 1 ||
      Nested.Unwind.check p [2] 5 24 then failureAt "exhausted search or missing target"
  for n in List.range 10 do
    for side in [false,true] do
      for grant in [false,true] do exercise p n side grant
  match HostReserve.entry bs (request 9 true (planned 9 true true)) with
  | .success out =>
    unless out.history.length == 1447 && out.state.ticks == 1175 && out.memory.next == 208 do
      failureAt "decoded result"
  | .rejected .. => failureAt "decoded execution"
  IO.println "42 exact runs and 570 cutoffs including every shorter fuel for 91 and 155 transitions."
  IO.println "Decoded Core completed 1175 ticks, 1447 transitions and 191 draws. Refused seventeen body edits, two byte edits, two exhausted searches and a missing target."
