import HostHeapLapSafety
import HeapRecords

/-! A synthetic, serialised Core program exercises a direct allocating
    helper in both a loop test and a loop body. The first allocation
    refusal in the test ends the loop. Replies to body draws may vary. -/
open Makoto.S1 Schema Raw Full HostReserve.StaticBox Lap
set_option autoImplicit false
set_option maxRecDepth 8192

private def failureAt {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private def span : Schema.Span := ⟨0,0,0⟩
private def word : Schema.Ty := .Int .I64
private def result : Schema.Ty := .Option (.Box word)
private def callAt (id site : Nat) : Stmt :=
  ⟨.Call (some 1) (.Fn id) [.Value (.Copy 0)] [],site,span⟩
private def dropAt (slot site : Nat) : Stmt := ⟨.Drop ⟨slot,[]⟩,site,span⟩

private def procedure (name : String) (types : List Schema.Ty) (ret : Schema.Ty) (body : Block) :
    Func :=
  let locals := types.zipIdx.map fun x => LocalDecl.mk (.Temp x.2) x.1 false false span
  ⟨⟨"lap",name⟩,true,false,false,false,[],[⟨0,.Value⟩],ret,locals,
    [],[],none,[],[.Alloc],some body,none,false,span⟩

private def helper := procedure "request" [word,result] result
  [callAt 0 0,⟨.Return (some (.Move 1)),1,span⟩]

private def decideAgain (b : Bool) (site : Nat) : Stmt :=
  ⟨.Let 3 (.Use (.Const (.Bool b))),site,span⟩

private def choices : List SwitchArm :=
  [⟨.Bind 1 [some 2],[dropAt 2 3,decideAgain true 4]⟩,⟨.None,[decideAgain false 5]⟩]
private def head : Block := [callAt 1 1,⟨.Switch (.Move 1) choices,2,span⟩]
private def body : Block := [callAt 1 6,dropAt 1 7]
private def parent (h : Block := head) (cond : Schema.Operand := .Copy 3)
    (b : Block := body) : Func :=
  procedure "repeat" [word,result,.Box word,.Bool] .Bool
    [⟨.While h cond [] [] b false,0,span⟩,⟨.Return (some (.Copy 3)),8,span⟩]
private def program (primitive child caller : Func) : Schema.Program :=
  ⟨"lap",["src/main.mkt"],[],[],[],[],[primitive,child,caller],[],some 2⟩

private def bytes (p : Schema.Program) : IO (List UInt8) := do
  let some (n,w) := Windows.CoreBytes.encode 512 (Schema.encode p) | failureAt "encoding"
  return (List.range n).map fun j => (w >>> (8*j)).toUInt8

private def obs : HostBox.Obs := fun _ _ => []

private def controls (alloc : Func) (p : Schema.Program) (f : Func) : IO Unit := do
  let changed (call : Func) (child := helper) (primitive := alloc) :=
    (Lap.check (program primitive child call) call 10 10).isSome
  let invalid := [parent head (.Copy 0),parent head (.Copy 99),parent [] (.Copy 3),
    parent head (.Copy 3) body.dropLast,
    parent head (.Copy 3) [callAt 99 6,dropAt 1 7],
    parent head (.Copy 3) [⟨.Break 0,6,span⟩],
    parent [callAt 1 1,⟨.Switch (.Move 1) choices.dropLast,2,span⟩],
    parent [callAt 1 1,⟨.Switch (.Move 1)
      [⟨.Bind 1 [some 2],[decideAgain true 4]⟩,⟨.None,[decideAgain false 5]⟩],2,span⟩]]
  for bad in invalid do
    if changed bad then failureAt "accepted invalid loop"
  if changed f {helper with effects := []} ||
      changed f {helper with body := some [callAt 1 0,⟨.Return (some (.Move 1)),1,span⟩]} ||
      changed f helper {alloc with intrinsic := none} ||
      changed {f with ret := word} then failureAt "accepted modified call or return"
  if (Lap.check p f 1 10).isSome || (Lap.check p f 10 1).isSome ||
      (Fork.measure p f 10).isSome then failureAt "unexpected scan"
  IO.println "Refused eight loop, four declaration or call and two search changes. The prior scanner refused the loop."

private def request (n mask : Nat) : HostBox.Request obs :=
  let oracle := fun i =>
    let j : Nat := i-17
    if j % 2 == 0 then decide (j / 2 < n) else mask.testBit (j / 2)
  ⟨2,[number 7 .I64],⟨8+11*n,2⟩,11+16*n,oracle,17,
    (fun _ a => Host.fallback obs a.call a.initial),Effects.World.finite [],Calls.noInput⟩

private def exercise (p : Schema.Program) (n mask : Nat) : IO Unit := do
  let req := request n mask
  let issued := n + ((List.range n).filter mask.testBit).length
  match HostReserve.enter p req with
  | .success out =>
    let ids := out.value.owners ++ Calls.engine.books out.memory.host.calls
    unless out.value == bit false && out.state.ticks == req.budget.steps &&
        out.history.length == req.fuel && out.memory.next == 18+2*n &&
        ids.mergeSort == List.range' 1 issued do failureAt s!"unexpected completion {n}/{mask}"
  | .rejected .. => failureAt s!"rejected {n}/{mask}"
  for short in [{req with budget := {req.budget with depth := 0}},
      {req with budget := {req.budget with depth := 1}},
      {req with budget := {req.budget with steps := 7+11*n}},
      {req with fuel := 10+16*n},{req with oracle := fun _ => true}] do
    match HostReserve.enter p short with
    | .rejected .limit .. => pure ()
    | _ => failureAt s!"expected limit {n}/{mask}"

def main : IO Unit := do
  let some alloc := Heap.Contracts.record word "i64" .BoxTryNew | failureAt "allocator"
  let bs ← bytes (program alloc helper (parent))
  let some (p,f,_,a) := Lap.verify bs 2 10 10 | failureAt "decoded loop check"
  if (Lap.verify (bs ++ [10]) 2 10 10).isSome then failureAt "trailing byte"
  for tag in [Intrinsic.Heap .BoxTryNew,.Heap .VecTryReserve,.Host .Sleep] do
    let foreign := {helper with intrinsic := some tag}
    let edited := {p with fns := p.fns ++ [foreign]}
    let some q := Raw.decodeAll (← bytes edited) | failureAt "declaration did not decode"
    unless (Lap.check q f 10 10).isSome &&
        (Lap.verify (← bytes edited) 2 10 10).isNone do failureAt "accepted body on intrinsic"
  IO.println "Refused three decoded declarations with unexpected intrinsic bodies."
  unless a.ticks == 11 && a.moves == 25 && a.draws == 2 && a.depth == 1 do
    failureAt "changed bound"
  controls alloc p f
  let mut runs := 0
  for n in List.range 6 do
    for mask in List.range (2^n) do
      exercise p n mask
      runs := runs + 1
  for mask in [0,2^25-1] do
    exercise p 25 mask
    runs := runs + 1
  let req := request 25 0
  let wide := {req with budget := ⟨2+26*a.ticks,1+a.depth⟩,fuel := 2+26*a.moves}
  match HostReserve.entry bs wide with
  | .success out =>
    unless out.value == bit false && out.history.length == 411 && out.state.ticks == 283 &&
        out.memory.next == 68 do failureAt "decoded result"
  | .rejected .. => failureAt "decoded execution"
  IO.println s!"{runs} exact runs and {5*runs} cutoffs. Decoded Core completed 25 rounds and 51 draws. Trailing byte refused."
