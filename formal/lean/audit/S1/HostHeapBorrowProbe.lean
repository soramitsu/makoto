import HostHeapBorrowSafety
import HeapRecords

/-! Each frame borrows a vector, moves another into the recursive
    call and receives it back by value. A refused reserve resumes
    the loop. The base case is an early return inside the switch. -/
open Makoto.S1 Schema Raw Full HostReserve.StaticBox Lap
set_option autoImplicit false
set_option maxRecDepth 8192

private def failureAt {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private def span : Schema.Span := ⟨0,0,0⟩
private def word : Schema.Ty := .Int .I64
private def vec : Schema.Ty := .Vec word
private def dropAt (slot site : Nat) : Stmt := ⟨.Drop ⟨slot,[]⟩,site,span⟩
private def procedure (name : String) (next edit : Nat) : Func :=
  let types : List Schema.Ty :=
    [vec,vec,.Int .Usize,word,vec,.Bool,vec,.Option (.Box word),.Box word]
  let locals := types.zipIdx.map fun x => LocalDecl.mk (.Temp x.2) x.1 false (x.2 == 4) span
  let move := fun j i => Stmt.mk (.Let 4 (.Use (.Move j))) i span
  let reserve := fun j i => Stmt.mk (HostReserve.kind 5 1 j (.Copy 2)) i span
  let give : Stmt := ⟨.Return (some (.Move (if edit == 8 then 0 else 4))),13,span⟩
  let target := if edit == 2 then 99 else next
  let loan := if edit == 3 then 4 else 0
  let call : Stmt := ⟨.Call (some (if edit == 4 then 4 else 6)) (.Fn target)
    [.Mut ⟨loan,[]⟩,.Value (.Move 4),
    .Value (.Copy 2),.Value (.Copy 3)] [],5,span⟩
  let again : Block := [dropAt 8 4,call,move (if edit == 5 then 1 else 6) 6,reserve 0 7,
    ⟨.If (.Copy 5) [⟨.Break 0,9,span⟩] [⟨.Continue (if edit == 6 then 1 else 0),10,span⟩],8,span⟩]
  let stop : Block := [reserve 0 11,reserve (if edit == 7 then 1 else 4) 12,give]
  let body : Block := [⟨.Call (some 7) (.Fn 2) [.Value (.Copy 3)] [],2,span⟩,
    ⟨.Switch (.Move 7) [⟨.Bind 1 [some 8],again⟩,⟨.None,stop⟩],3,span⟩]
  let code : Block := [move 1 0,⟨.While [] (.Const (.Bool true)) [] [] body false,1,span⟩,
    reserve 4 14,{give with site := 15}]
  ⟨⟨"borrow",name⟩,true,false,false,false,[],[⟨0,.RefMut⟩,⟨1,.Value⟩,⟨2,.Value⟩,⟨3,.Value⟩],vec,locals,
    [],[],none,[],[.Alloc],some (if edit == 1 then [] else code),none,false,span⟩

private def program (ops : List Func) (edit : Nat) (self : Bool := false) : Schema.Program :=
  let caller := procedure "outer" (if self then 3 else 4) 0
  ⟨"borrow",["src/main.mkt"],[],[],[],[],ops ++ [caller,procedure "inner" 3 edit],[],some 3⟩

private def bytes (p : Schema.Program) : IO (List UInt8) := do
  let some (n,w) := Windows.CoreBytes.encode 512 (Schema.encode p) | failureAt "encoding"
  return (List.range n).map fun j => (w >>> (8*j)).toUInt8

private def obs : HostBox.Obs := fun _ _ => []

private def left (id cap : Nat) := Full.Value.node (.vec (some id) cap) [number 31 .I64]
private def right (id cap : Nat) := Full.Value.node (.vec (some id) cap) [number 42 .I64,number 43 .I64]

private def request (k n ticks moves : Nat) (draws : List Bool) : HostBox.Request obs :=
  ⟨3,[left 40 2,right 80 4,number n .Usize,number 7 .I64],⟨ticks,k+1⟩,moves,
    fun i => draws[i-17]?.getD true,17,(fun _ a => Host.fallback obs a.call a.initial),
    Effects.World.finite [],Calls.noInput⟩

private def limit (p : Schema.Program) (x : HostBox.Request obs) : IO Unit := do
  match HostReserve.enter p x with
  | .rejected .limit .. => pure ()
  | _ => failureAt "resource limit"

private def test (p : Schema.Program) (k n : Nat) (retry : Bool) (draws : List Bool)
    (loan value : Full.Value) : IO Unit := do
  let ticks := 8 + (if retry then 17 else 13)*k
  let moves := 10 + (if retry then 21 else 15)*k
  let req := request k n ticks moves draws
  let .success out := HostReserve.enter p req | failureAt s!"execution {k} {n} {draws}"
  let ids := out.value.owners ++ Calls.engine.books out.memory.host.calls
  let issued := (draws.filter id).length
  unless out.value == value && out.memory.host.calls.live.store.locals[0]? == some loan &&
      out.memory.host.calls.saved.isEmpty && out.memory.host.calls.room == k &&
      out.state.ticks == ticks && out.history.length == moves &&
      out.memory.next == 17+draws.length && ids.mergeSort == [40,80] ++ List.range' 81 issued do
    failureAt s!"trace {k} {n} {draws} {out.state.ticks} {out.history.length} {out.memory.next} {ids}"
  for cut in [{req with budget := ⟨ticks,k⟩},{req with budget := ⟨ticks-1,k+1⟩},
      {req with fuel := moves-1},{req with fuel := 0},{req with oracle := fun _ => true}] do
    limit p cut

private def exercise (p : Schema.Program) (k : Nat) : IO Unit := do
  let first := List.replicate k true ++ [false]
  test p k 0 false first (left 40 2) (right 80 4)
  test p k 18446744073709551615 true (first ++ List.replicate k false) (left 40 2) (right 80 4)
  test p k 23 true (first ++ List.replicate (2+4*k) false) (left 40 2) (right 80 4)
  test p k 23 false (first ++ [true,true]) (left (81+k) 24) (right (82+k) 25)
  test p k 23 false (first ++ [true] ++ List.replicate k false ++ [true])
    (left (81+k) 24) (right (82+k) 25)
  if k > 0 then
    test p k 23 false (first ++ [false,true,true]) (left (82+k) 24) (right (81+k) 25)

def main : IO Unit := do
  let some ops := [.VecNew,.VecTryReserve,.BoxTryNew].mapM (Heap.Contracts.record word "i64")
    | failureAt "allocator"
  let bs ← bytes (program ops 0)
  let some (p,f) := Nested.Borrow.verify bs 3 [3,4] 5 24 | failureAt "check"
  let single ← bytes (program ops 0 true)
  let some (q,_) := Nested.Borrow.verify single 3 [3] 5 24 | failureAt "self recursion"
  for edit in List.range' 1 8 do
    let changed ← bytes (program ops edit)
    unless (Raw.decodeAll changed).isSome do failureAt s!"edited Core {edit}"
    if (Nested.Borrow.verify changed 3 [3,4] 5 24).isSome then failureAt s!"accepted change {edit}"
  for altered in [bs.dropLast,bs ++ [10]] do
    if (Nested.Borrow.verify altered 3 [3,4] 5 24).isSome then failureAt "byte edit"
  if Nested.Borrow.check p [3] 5 24 || Nested.Borrow.check p [3,4] 0 24 ||
      Nested.Borrow.check p [3,4] 5 1 || (Nested.Storage.inspect p f 5 24).isSome then
    failureAt "missing recursive target or exhausted search"
  let args := [number 23 .Usize,number 7 .I64]
  unless (HostReserve.StaticVec.arguments p f (left 40 2 :: right 80 4 :: args)).isSome do
    failureAt "named external vectors"
  let unnamed := Full.Value.node (.vec none 2) [number 31 .I64]
  if (HostReserve.StaticVec.arguments p f (unnamed :: right 80 4 :: args)).isSome ||
      (HostReserve.StaticVec.arguments p f (left 40 2 :: right 40 4 :: args)).isSome then
    failureAt "missing or duplicate external name"
  for k in List.range 10 do
    exercise p k
    exercise q k
  let draws := List.replicate 9 true ++ [false,false,true,true]
  let req := request 9 23 125 145 draws
  let .success out := HostReserve.entry bs req | failureAt "decoded execution"
  unless out.value == right 90 25 && out.memory.host.calls.live.store.locals[0]? == some (left 91 24)
      && out.memory.next == 30 && out.state.ticks == 125 && out.history.length == 145 do
    failureAt "decoded trace"
  for fuel in List.range 145 do limit p {req with fuel}
  IO.println "Self and mutual recursion, 118 exact runs, 735 resource limits, 8 decoded code changes, 2 byte changes, 2 malformed inputs and 3 incomplete checks."
  IO.println "Ten active frames, 13 draws, 125 ticks and 145 transitions. Returned name 90 and restored name 91."
