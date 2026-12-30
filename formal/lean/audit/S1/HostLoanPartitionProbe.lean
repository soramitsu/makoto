import HostLoanPartitionBytes

/-! Replay a real program with two endpoints copied to distinct check
    destinations. Exercise both argument orders, empty ranges, an element
    at an exclusive upper endpoint, and a second split after a nested call. -/
open Makoto.S1 Schema Raw Full Calls.Partition
set_option autoImplicit false
set_option maxRecDepth 8192

private def failCase {α : Type} (s : String) : IO α := throw (IO.userError s)

private def array (xs : List Nat) : Full.Value :=
  .node .array (xs.map fun (n : Nat) => number n .U8)

private def inputs (id width mid : Nat) (flag : Bool) :=
  [array (List.range' 20 width),number mid .Usize] ++ (if id == 11 then [bit flag] else [])

private def expected (id width mid : Nat) : Full.Value :=
  array ((List.range width).map fun i =>
    if id == 8 then (if i == 0 then 2 else 20+i)
    else if i == mid then (if id == 10 then 4 else if id == 7 then 1 else 2)
    else if i == 0 then (if id == 10 then 3 else if id == 7 then 2 else 1)
    else 20+i)

private def run (p : Schema.Program) (id width mid : Nat) (flag : Bool) : IO Unit := do
  let args := inputs id width mid flag
  let .success out := Calls.enter p id args ⟨180,3⟩ 240 | failCase s!"call {id} {width} {mid}"
  unless out.memory.live.store.locals[0]? == some (expected id width mid) &&
      out.memory.live.store.locals[1]? == some (number mid .Usize) && out.value == unit do
    failCase s!"writeback {id} {width} {mid}"
  for (budget,fuel) in [((⟨0,3⟩ : Budget),240),(⟨180,1⟩,240),(⟨180,3⟩,0)] do
    let .rejected .limit .. := Calls.enter p id args budget fuel | failCase "limit"

private def bounds (p : Schema.Program) (id width mid : Nat) : IO Unit := do
  let .rejected .bounds .. := Calls.enter p id (inputs id width mid true) ⟨180,3⟩ 240 |
    failCase "out-of-bounds endpoint"

private def controls (p : Schema.Program) : IO Unit := do
  let some f := p.fns[6]? | failCase "split"
  let some [a,b,c,d,e] := f.body | failCase "split shape"
  let .RangeCheck q (.Copy 1) hi 5 6 := c.kind | failCase "copied endpoint"
  let .Call dst target args gs := d.kind | failCase "split call"
  unless Calls.duties args == [.between 2 3 5 6] do failCase "expected dynamic claim"
  let edit := fun (body : Raw.Block) => {p with fns := p.fns.set 6 {f with body := some body}}
  let zero := Operand.Const (.Int "0" .Usize)
  let overlap := edit [a,b,{c with kind := .RangeCheck q zero hi 5 6},d,e]
  unless Calls.accepts rule overlap && !verify overlap 40 do failCase "overlap"
  let badArgs := [Arg.Mut ⟨0,[.Range 2 1]⟩,.Mut ⟨0,[.Range 5 6]⟩]
  let missing := edit [a,b,c,{d with kind := .Call dst target badArgs gs},e]
  unless scanAll missing 40 && !verify missing 40 do failCase "missing ticket"
  for k in [StmtKind.Let 1 (.Len q),.Let 1 (.Use zero),.Let 4 (.Use (.Move 1))] do
    if scanAll (edit [a,b,{b with kind := k},c,d,e]) 40 then failCase "stale source"
  let some g := p.fns[10]? | failCase "prefix"
  let some [r,i,x,t] := g.body | failCase "prefix shape"
  let .BoundsCheck 4 (.Copy 1) atRoot := i.kind | failCase "copied element"
  let bad := [r,{i with kind := .BoundsCheck 4 zero atRoot},x,t]
  let inside := {p with fns := p.fns.set 10 {g with body := some bad}}
  unless Calls.accepts rule inside && !verify inside 40 do failCase "element inside slice"

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected partition Core"
  let bs := (← IO.FS.readBinFile path).data.toList
  let some p := checkedCore bs 40 | failCase "package"
  unless (p.fns.filter fun f => f.body.isSome).map (·.name.name) ==
      ["mark","split","reverse","empty","endpoint","prefix","nested","main"] &&
      !(Calls.accepts (Calls.sureWith true) p) do failCase "compiled fixture"
  if verify p 1 || (checkedCore (bs ++ [10]) 40).isSome ||
      (checkedCore bs.dropLast 40).isSome then failCase "traversal and bytes"
  controls p
  for width in List.range 6 do
    for mid in List.range (width+1) do
      for id in [6,7,8,11] do run p id width mid true
      run p 11 width mid false
      if mid < width then run p 10 width mid true
      else bounds p 10 width mid
    for id in [6,7,8,10,11] do bounds p id width (width+1)
  let .success out := Calls.entryAt (bs.length+1) bs 11 (inputs 11 5 3 false) ⟨180,3⟩ 240 |
    failCase "decoded entry"
  unless out.memory.live.store.locals[0]? == some (expected 11 5 3) do failCase "decoded writeback"
  IO.println "Partition loans, 120 writebacks, 36 bounds faults, 360 cutoffs, 6 code edits, 2 byte edits and low traversal fuel refused"
