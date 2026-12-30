import HostProjectedFlowAll
import HeapRecords

/-! A grant controls entry into a second reservation loop. Check
    the exact heap, ticks and control costs of each path, including
    one bad inner index that refusal of the first request can hide. -/
open Makoto.S1 Schema Raw Full HostReserve.Projected.Flow
set_option autoImplicit false
set_option maxRecDepth 8192

private def failAt {α : Type} (msg : String) : IO α := throw (IO.userError msg)
private def span : Schema.Span := ⟨0,0,0⟩
private def word : Schema.Ty := .Int .I64
private def vec : Schema.Ty := .Vec word
private def maxWord : Nat := 18446744073709551615

private def flag (slot site : Nat) (b : Bool) : Stmt :=
  ⟨.Let slot (.Use (.Const (.Bool b))),site,span⟩
private def loopAt (slot site : Nat) (body : Block) : Stmt :=
  ⟨.While [] (.Copy slot) [] [] body false,site,span⟩
private def reserve (slot ticket site : Nat) : Stmt :=
  ⟨.Call (some slot) (.Fn 0) [.Mut ⟨5,[.Index ticket]⟩,.Value (.Copy 3)] [],site,span⟩

private def caller (edit : Nat) : Func :=
  let types : List Schema.Ty := [.Vec vec,.Int .Usize,.Int .Usize,.Int .Usize,
    .Bool,.Vec vec,.Int .Usize,.Bool,.Bool,.Int .Usize,.Bool,.Bool]
  let locals := types.zipIdx.map fun x =>
    LocalDecl.mk (.Temp x.2) x.1 false (x.2 == 5 && edit != 1) span
  let inner : Block :=
    [⟨.BoundsCheck 9 (.Copy (if edit == 2 then 4 else 2)) ⟨5,[]⟩,8,span⟩,
     reserve 11 (if edit == 3 then 2 else 9) 9,flag 10 10 (edit == 9)]
  let success : Block := [flag 10 6 true,loopAt (if edit == 4 then 3 else 10) 7 inner]
  let denied : Block := if edit == 5 then [⟨.Drop ⟨5,[]⟩,13,span⟩] else []
  let outer : Block :=
    [⟨.BoundsCheck 6 (.Copy 1) ⟨5,[]⟩,3,span⟩,reserve 7 6 4,
     ⟨.If (.Copy (if edit == 6 then 2 else 7)) success denied,5,span⟩,flag 8 11 (edit == 10)]
  let code : Block := [⟨.Let 5 (.Use (.Move 0)),0,span⟩,⟨.Let 8 (.Use (.Copy 4)),1,span⟩,
    loopAt 8 2 outer,⟨.Return (some (.Move (if edit == 7 then 0 else 5))),12,span⟩]
  ⟨⟨"dynamic","nested"⟩,true,false,false,false,[],
    [⟨0,.Value⟩,⟨1,.Value⟩,⟨2,.Value⟩,⟨3,.Value⟩,⟨4,.Value⟩],
    .Vec vec,locals,[],[],none,[],if edit == 8 then [] else [.Alloc],some code,none,false,span⟩

private def bytes (op : Func) (edit : Nat) : IO (List UInt8) := do
  let p : Schema.Program :=
    ⟨"dynamic",["src/main.mkt"],[],[],[],[],[op,caller edit],[],some 1⟩
  let some (n,w) := Windows.CoreBytes.encode 512 (Schema.encode p) | failAt "encoding"
  return (List.range n).map fun j => (w >>> (8*j)).toUInt8

private def obs : HostBox.Obs := fun _ _ => []
private def pair (a b : Nat) : Full.Value :=
  let child := fun old id value => Full.Value.node (.vec (some id) (if old == id then 2 else 24))
    [number value .I64]
  .node (.vec (some 90) 2) [child 40 a 11,child 80 b 22]

private def request (i j n : Nat) (enter first second : Bool) : HostBox.Request obs :=
  ⟨1,[pair 40 80,number i .Usize,number j .Usize,number n .Usize,bit enter],⟨17,1⟩,30,
    fun k => if k == 17 then first else second,17,(fun _ a => Host.fallback obs a.call a.initial),
    Effects.World.finite [],Calls.noInput⟩

private def test (bs : List UInt8) (i j n : Nat) (enter first second : Bool) : IO Unit := do
  let req := request i j n enter first second
  let desc := s!"{i} {j} {n} {enter} {first} {second}"
  let .success out := HostReserve.Projected.entry bs req | failAt s!"execution {desc}"
  let ask := enter && n == 23
  let grant := ask && first
  let askAgain := grant && i != j
  let more := askAgain && second
  let inner := enter && (n == 1 || grant)
  let owner := fun idx id => if grant && idx == i then 91 else if more && idx == j then 92 else id
  let retired := (if more then [if j == 0 then 40 else 80] else []) ++
    (if grant then [if i == 0 then 40 else 80] else [])
  let steps := if inner then 17 else if enter then 10 else 5
  let fuel := if inner then 30 else if enter then 17 else 7
  unless out.value == pair (owner 0 40) (owner 1 80) &&
      Calls.engine.books out.memory.host.calls == retired &&
      out.memory.stock.length + retired.length == req.fuel &&
      out.memory.next == 17 + ask.toNat + askAgain.toNat &&
      out.state.ticks == steps && out.history.length == fuel do
    failAt s!"post {desc} ticks={out.state.ticks} history={out.history.length} cursor={out.memory.next}"

def main : IO Unit := do
  let some op := Heap.Contracts.record word "i64" .VecTryReserve | failAt "missing intrinsic"
  let bs ← bytes op 0
  let req := request 0 1 23 true false false
  unless (verify bs req 24).isSome do failAt "nested static scan"
  unless (qualify bs req 24).isSome do failAt "finite coverage"
  for (i,j) in [(0,1),(1,0),(0,0)] do
    for n in [1,23,maxWord] do
      unless (qualify bs (request i j n true false false) 24).isSome do failAt "valid inputs"
      for first in [false,true] do
        for second in [false,true] do test bs i j n true first second
  for edit in List.range' 1 8 do
    let changed ← bytes op edit
    unless (Raw.decodeAll changed).isSome do failAt "edited Core"
    if (verify changed req 24).isSome then failAt s!"accepted edit {edit}"
  for bad in [bs.dropLast,bs ++ [10]] do
    if (verify bad req 24).isSome then failAt "byte edit"
  if (verify bs req 3).isSome then failAt "exhausted static scan"
  let invalid := {req with args := [pair 40 40,number 0 .Usize,number 1 .Usize,number 23 .Usize,bit true]}
  if (qualify bs invalid 24).isSome then failAt "aliased owners"
  let skip := {request 2 maxWord 23 false true true with budget := ⟨5,1⟩,fuel := 7}
  unless (qualify bs skip 24).isSome do failAt "untaken branch"
  let .success short := HostReserve.Projected.entry bs skip | failAt "short path"
  unless short.state.ticks == 5 && short.history.length == 7 && short.value == pair 40 80 &&
      short.memory.next == 17 do failAt "untaken path changed storage"
  let bad := request 0 2 23 true false false
  unless (verify bs bad 24).isSome do failAt "static scan depended on runtime index"
  let .success _ := HostReserve.Projected.entry bs bad | failAt "first refusal hides bad index"
  if (qualify bs bad 24).isSome then failAt "missed inner index under alternative grant"
  let .rejected .bounds 8 11 := HostReserve.Projected.entry bs {bad with oracle := fun _ => true}
    | failAt "wrong bounds position"
  for short in [{req with fuel := 29},{req with budget := ⟨16,1⟩}] do
    let .success _ := HostReserve.Projected.entry bs short | failAt "short refusal path"
    if (qualify bs short 24).isSome then failAt "missed longer path"
    let .rejected .limit .. := HostReserve.Projected.entry bs {short with oracle := fun _ => true}
      | failAt "missing longer-path limit"
  for edit in [9,10] do
    let again ← bytes op edit
    unless (verify again req 24).isSome do failAt "back-edge invariant"
    if (qualify again req 24).isSome then failAt "unbounded loop"
    let .rejected .limit .. := HostReserve.Projected.entry again {req with oracle := fun _ => true}
      | failAt "loop exhaustion"
  IO.println "Checked 36 reservation paths through nested loops and an untaken path with invalid indices."
  IO.println "Excluded 8 Core edits, 2 byte edits, aliases, shallow search, a hidden fault, 2 short budgets and 2 repeating loops."
