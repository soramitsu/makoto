import HostHeapReentrantSafety
import HostHeapLayerCheck
import HeapRecords

/-! Synthetic decoded Core with self and mutual recursion. Each
    activation first loops over allocating helpers. A successful
    request retains its own box across a recursive call. A refusal
    uses a final helper whose result must reach the outer caller. -/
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

private def worker (name : String) (peer : Nat) (edit : Nat := 0) : Func :=
  let hit := [callAt (if edit == 6 then 99 else peer) 10 5,
    dropAt (if edit == 7 then 5 else 3) 11]
  let missed := [callAt (if edit == 8 then 99 else 1) 12 5]
  let choice : Stmt := ⟨.Switch (.Move 2)
    [⟨.Bind 1 [some 3],hit⟩,⟨.None,missed⟩],9,span⟩
  procedure name [word,.Bool,result,.Box word,.Bool,result] result
    [inner 0 edit,callAt 1 8 2,choice,⟨.Return (some (.Move (if edit == 9 then 2 else 5))),13,span⟩]

private def program (alloc : Func) (pair : Bool) (edit : Nat := 0) : Schema.Program :=
  let calls := if pair then [worker "first" 3,worker "other" 2 edit] else [worker "solo" 2 edit]
  ⟨"lap",["src/main.mkt"],[],[],[],[],[alloc,helper] ++ calls,[],some 2⟩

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

private def planned (rounds : Nat) (grant : Bool) : Trace :=
  let paid := (List.range rounds).foldl (fun t i =>
    (t.add (spin (i%4))).add ⟨7,8,[true]⟩) (Trace.mk 0 0 [])
  (paid.add (spin 2)).add ⟨8,9,[false,grant]⟩

private def request (n : Nat) (t : Trace) : HostBox.Request obs :=
  ⟨2,[number 7 .I64],⟨t.ticks,n+2⟩,t.moves,
    fun i => t.draws[i-17]?.getD true,17,(fun _ a => Host.fallback obs a.call a.initial),
    Effects.World.finite [],Calls.noInput⟩

private def limit (p : Schema.Program) (x : HostBox.Request obs) : IO Unit := do
  match HostReserve.enter p x with
  | .rejected .limit .. => pure ()
  | _ => failureAt s!"expected limit with fuel {x.fuel}"

private def exercise (p : Schema.Program) (n : Nat) (grant : Bool) : IO Unit := do
  let t := planned n grant
  let req := request n t
  let issued := (t.draws.filter id).length
  match HostReserve.enter p req with
  | .success out =>
    let ids := out.value.owners ++ Calls.engine.books out.memory.host.calls
    unless out.value.owners == (if grant then [issued] else []) && out.state.ticks == t.ticks &&
        out.history.length == t.moves && out.memory.next == 17+t.draws.length &&
        ids.mergeSort == List.range' 1 issued do
      failureAt s!"unexpected completion {n}/{grant}"
  | .rejected .. => failureAt s!"rejected {n}/{grant}"
  for short in [{req with budget := ⟨t.ticks,0⟩},{req with budget := ⟨t.ticks,n+1⟩},
      {req with budget := ⟨t.ticks-1,n+2⟩},{req with fuel := t.moves-1},
      {req with fuel := 0},{req with fuel := 4},{req with oracle := fun _ => true},
      {req with oracle := fun i => i%2 == 0}] do
    limit p short
  if n == 2 && grant then
    for fuel in List.range t.moves do limit p {req with fuel}

private def winding (alloc : Func) (child : Nat) : Schema.Program :=
  let outer := loopAt 0 ([inner 1] ++ testBlock 9) [callAt child 14 2,dropAt 2 15]
  let run := procedure "wind" [word,.Bool,result,.Box word,.Bool] result
    [outer,callAt 1 16 2,⟨.Return (some (.Move 2)),17,span⟩]
  ⟨"lap",["src/main.mkt"],[],[],[],[],[alloc,helper,run],[],some 2⟩

private def inLoop (alloc : Func) : IO Unit := do
  let bs ← bytes (winding alloc 2)
  let some (p,_) := Nested.Reentrant.verify bs 2 [1,2] 5 24 | failureAt "nested recursion"
  if Nested.Reentrant.check (winding alloc 99) [1,2] 5 24 then failureAt "missing loop target"
  for n in List.range 8 do
    let start := (List.replicate n [false,true]).flatten
    let stop := (List.replicate (n+1) [false,false,true]).flatten
    let trace : Trace := ⟨18+34*n,24+48*n,start++stop⟩
    let req := request n trace
    match HostReserve.enter p req with
    | .success out =>
      let ids := out.value.owners ++ Calls.engine.books out.memory.host.calls
      unless out.value.owners == [2*n+1] && out.state.ticks == trace.ticks &&
          out.history.length == trace.moves && out.memory.next == 17+5*n+3 &&
          ids.mergeSort == List.range' 1 (2*n+1) do failureAt s!"unexpected winding {n}"
    | .rejected .. => failureAt s!"rejected winding {n}"
    limit p {req with fuel := trace.moves-1}
    limit p {req with budget := ⟨trace.ticks,n+1⟩}
    limit p {req with oracle := fun i => i%2 == 0}

def main : IO Unit := do
  let some alloc := Heap.Contracts.record word "i64" .BoxTryNew | failureAt "allocator"
  inLoop alloc
  for pair in [false,true] do
    let ids := if pair then [3,1,2] else [2,1]
    let bs ← bytes (program alloc pair)
    let some (p,f) := Nested.Reentrant.verify bs 2 ids 5 24 | failureAt s!"decoded check {pair}"
    if (Nested.Layer.check p 5 24 6 f).isSome then failureAt "prior scanner traversed cycle"
    if (Nested.Reentrant.verify (bs ++ [10]) 2 ids 5 24).isSome ||
       (Nested.Reentrant.verify bs.dropLast 2 ids 5 24).isSome then failureAt "changed bytes"
    for edit in List.range' 1 9 do
      if Nested.Reentrant.check (program alloc pair edit) ids 5 24 then
        failureAt s!"accepted recursive edit {pair}/{edit}"
    for missed in [[],[1],[2],99::ids,0::ids] do
      if (Nested.Reentrant.verify bs 2 missed 5 24).isSome then failureAt "accepted bad table"
    if pair && Nested.Reentrant.check p [1,2] 5 24 then failureAt "missing mutual target"
    if Nested.Reentrant.check p ids 0 24 || Nested.Reentrant.check p ids 5 1 then
      failureAt "exhausted search"
    for n in List.range 10 do
      for grant in [false,true] do exercise p n grant
    match HostReserve.entry bs (request 9 (planned 9 true)) with
    | .success out =>
      unless out.history.length == 405 && out.state.ticks == 295 && out.memory.next == 66 do
        failureAt "decoded result"
    | .rejected .. => failureAt "decoded execution"
  IO.println "Self and mutual recursion passed 48 exact runs and 550 cutoffs, including every shorter fuel for two 103-transition runs."
  IO.println "Decoded Core completed 295 ticks, 405 transitions and 49 draws. Refused 19 body edits, 11 target sets, four exhausted searches and four byte changes."
