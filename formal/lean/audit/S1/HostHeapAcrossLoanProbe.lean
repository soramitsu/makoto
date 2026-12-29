import HostHeapAcrossPackage

/-! Keep incoming exclusive slices live across two nested calls.
    Derive the source obligations from parsed clauses in every body. -/
open Makoto.S1 Schema Raw Full HostReserve.StaticBox.Across
set_option autoImplicit false
set_option maxRecDepth 8192

private def failCase {α : Type} (s : String) : IO α := throw (IO.userError s)
private def obs : HostBox.Obs := fun _ _ => []


private def run (p : Schema.Program) (left right : Full.Value) (mask : Nat) : IO Unit := do
  let n := number (-31) .I64
  let req : HostBox.Request obs := ⟨7,[left,right,n],⟨18,3⟩,18,fun i => mask.testBit (i-23),23,
    (fun _ a => Host.fallback obs a.call a.initial),Effects.World.finite [],Calls.noInput⟩
  let .success out := HostReserve.enter p req | failCase "driver"
  let ids := left.owners ++ right.owners
  let first := ids.foldr Nat.max 0 + 1
  let mut fresh := first
  let mut payload := n
  for (step,i) in [2,5,10,13].zipIdx do
    if i == 2 then payload := n
    if mask.testBit i then
      payload := .node .some [.node (.box fresh) [payload]]
      fresh := fresh+1
    else payload := .node .none []
    let some cut := out.history[step]? | failCase "draw"
    unless cut.next == 24+i && (Calls.engine.books cut.host.calls).mergeSort ==
        (ids ++ List.range' first (fresh-first)).mergeSort do failCase "draw inventory"
  let store := out.memory.host.calls.live.store
  unless out.value == payload && out.memory.next == 27 && out.state.ticks == 18 &&
      store.locals[0]? == some left && store.locals[1]? == some right &&
      (store.retired ++ out.value.owners).mergeSort == List.range' first (fresh-first) do
    failCase "loan writeback"
  for small in [{req with budget := ⟨17,3⟩},{req with budget := ⟨18,2⟩},{req with fuel := 17}] do
    let .rejected .limit .. := HostReserve.enter p small | failCase "budget cutoff"

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected loan Core"
  let bs := (← IO.FS.readBinFile path).data.toList
  let some p := verify bs 6 | failCase "package"
  let some f := p.fns[7]? | failCase "caller"
  let some cost := measure p f 6 | failCase "cost"
  unless f.name.name == "send" && cost.ticks == 18 && cost.draws == 4 && cost.depth == 3 &&
      (p.fns.filter fun g => g.body.isSome).map (·.ensures.length) == [1,1,2,0] do
    failCase "compiled fixture"
  let [l,r] := f.ensures | failCase "two slice lengths"
  let .Binary .Eq lhs rhs := l.prop.kind | failCase "left equality"
  let .Binary .Eq rhs' oldR := r.prop.kind | failCase "right equality"
  for kind in [SpecKind.Binary .Ne lhs rhs,.Binary .Eq lhs lhs,.Binary .Eq rhs lhs,
      .Binary .Eq lhs oldR,.Binary .Eq rhs' rhs,.Binary .Eq lhs {rhs with ty := .Int .U64}] do
    let bad := {l with prop := {l.prop with kind := kind}}
    for claims in [[bad,r],[l,r,bad]] do
      if accepts {p with fns := p.fns.set 7 {f with ensures := claims}} 6 then
        failCase "unchecked clause"
  let noneHeld : Full.Value := .node .array []
  let a : Full.Value := .node .array [.node .some [.node (.box 20) [number 4 .I64]]]
  let b : Full.Value := .node .array [.node .none [],.node .some [.node (.box 22) [number 12 .I64]]]
  for (x,y) in [(noneHeld,noneHeld),(noneHeld,b),(a,b),(b,a)] do
    for mask in List.range 16 do run p x y mask
  for bad in [[a,a,number 4 .I64],[b,b,number 4 .I64],[a,b,number 4 .U64],[a,b]] do
    if (Calls.prepare p f bad).isSome then failCase "invalid loan inputs"
  IO.println "Loan lengths, 4 parsed clauses, 64 runs, 256 draw checks, 192 cutoffs, 12 clause and 4 input edits refused"
