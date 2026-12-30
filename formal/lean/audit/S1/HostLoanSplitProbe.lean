import HostLoanPartitionTable

/-! Execute the original split example, including the checked subtraction
    supplying the first mutable element and both copies of the split point.
    The ghost projection is used only for the location check. -/
open Makoto.S1 Schema Raw Full Calls.Partition
open Goal.Erased.Interleaved.Table (table)
set_option autoImplicit false
set_option maxRecDepth 8192

private def failCase {α : Type} (s : String) : IO α := throw (IO.userError s)

private def array (xs : List Nat) : Full.Value :=
  .node .array (xs.map fun (n : Nat) => number n .U32)

private def budget : Budget := ⟨1000,8⟩

private def merge (p : Schema.Program) (left right : List Nat) : IO Unit := do
  let xs := left ++ right
  let args := [array xs,number left.length .Usize]
  let .success out := Calls.enter p 10 args budget 2000 | failCase "merge"
  unless out.memory.live.store.locals[0]? == some (array xs.mergeSort) &&
      out.memory.live.store.locals[1]? == some (number left.length .Usize) && out.value == unit do
    failCase "merge writeback"

private def controls (p : Schema.Program) : IO Unit := do
  let some f := p.fns[12]? | failCase "sink"
  let some body := f.body | failCase "sink body"
  let some loop := body[4]? | failCase "loop"
  let .While hd cond inv dec code flag := loop.kind | failCase "loop shape"
  let some sub := code[11]? | failCase "offset"
  let .Let 15 (.Binary .Sub (.Copy 6) (.Const (.Int "1" .Usize))) := sub.kind | failCase "subtraction"
  let some call := code[14]? | failCase "swap"
  let .Call dst target args gs := call.kind | failCase "swap shape"
  unless Calls.duties args == [.differ 16 17] do failCase "element pair"
  let edit := fun (steps : Raw.Block) =>
    let changed := {loop with kind := .While hd cond inv dec steps flag}
    {p with fns := p.fns.set 12 {f with body := some (body.set 4 changed)}}
  let amount := fun op text => edit (code.set 11
    {sub with kind := .Let 15 (.Binary op (.Copy 6) (.Const (.Int text .Usize)))})
  for (op,text) in [(BinOp.Add,"0"),(.Sub,"0"),(.SubWrap,"1"),(.AddWrap,"1")] do
    let changed := table (amount op text)
    unless Calls.accepts rule changed && !scanAll changed 128 do failCase "invalid offset"
  let without := [Arg.Mut ⟨0,[.Index 15]⟩,.Mut ⟨0,[.Index 17]⟩]
  let replaceCall := fun xs => table (edit (code.set 14 {call with kind := .Call dst target xs gs}))
  unless scanAll (replaceCall without) 128 && !verify (replaceCall without) 128 do
    failCase "unchecked index"
  let less := amount .Sub "2"
  for changed in [replaceCall args.reverse,table less,table (amount .Add "1")] do
    unless verify changed 128 do failCase "distinct offsets"
  let .rejected .overflow .. := Calls.enter less 12 [array [1,0]] budget 2000 |
    failCase "checked underflow"
  let .rejected .bounds .. := Calls.enter p 10 [array [1,2],number 3 .Usize] budget 2000 |
    failCase "out of bounds"
  for (b,n) in [((⟨1,8⟩ : Budget),2000),(⟨1000,1⟩,2000),(budget,0)] do
    let .rejected .limit .. := Calls.enter p 6 [] b n | failCase "resource limit"

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected split Core"
  let bs := (← IO.FS.readBinFile path).data.toList
  let some p := checkedTable bs 128 | failCase "projected package"
  unless (p.fns.filter fun f => f.body.isSome).map (·.name.name) ==
      ["print_all","main","merges_interleaved_halves","keeps_an_already_sorted_slice",
       "handles_an_empty_left_half","merge","swap","sink","merge_halves"] do failCase "fixture"
  let q := table p
  unless !verify p 128 && scanAll p 128 && !Calls.accepts (Calls.sureWith true) q &&
      !scanAll q 1 do failCase "scope"
  for id in [6,7,8,9] do
    let .success out := Calls.enter p id [] budget 2000 | failCase "original example"
    unless out.value == (if id == 6 then number 0 .U8 else unit) do failCase "example result"
  let halves : List (List Nat) := [[],[0],[1],[0,0],[0,1],[1,1]]
  for left in halves do
    for right in halves do merge p left right
  controls p
  IO.println "Split loans, 9 bodies, 4 example returns, 36 merges, 5 edits refused, 3 offsets checked, bounds, overflow and 3 cutoffs"
