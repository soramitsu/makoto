import DataBoxNestedEntry

/- Runtime controls on three compiled bodies. All three have calls
   below the top-level prefix accepted by DataBoxOracleRun. -/
open Makoto.S1 Schema Raw Full BoxOracle

private def failCase {α : Type} (s : String) : IO α := throw (IO.userError s)

private def target (p : Program) (name : String) : IO (Func × Nat) := do
  let some pair := p.fns.zipIdx.find? (fun (f,_) => f.name.modName == "main" && f.name.name == name)
    | failCase s!"missing {name}"
  if BoxOracle.function p pair.1 then failCase s!"{name} needs no nested allocation"
  unless Nested.function p pair.1 do failCase s!"nested refusal of {name}"
  if Nested.function p {pair.1 with effects := []} then failCase s!"missing allocation permission at {name}"
  return pair

private def budget : Budget := ⟨700,1⟩
private def fuel := 800

private def complete (result : BoxOracle.Result) (expected : Value)
    (draws grants : Nat) (retired : List Nat) : IO Unit := do
  match result with
  | .rejected why site ticks => failCase s!"rejected {reprStr why} at {site} after {ticks}"
  | .success out =>
    unless out.value == expected && out.memory.next == 9 + draws &&
        out.memory.stock == List.range' (1 + grants) (fuel - grants) &&
        out.memory.store.ids.isEmpty && out.memory.store.retired == retired do
      failCase s!"wrong result or ownership after {draws} draws with {grants} grants"

private def refused (result : BoxOracle.Result) (want : Fault) : IO Unit := do
  let .rejected why _ _ := result | failCase "expected refusal"
  unless why == want do failCase s!"expected {reprStr want}, got {reprStr why}"

private def wrong (p : Program) (f : Func) (code : Block) (index : Nat) (k : StmtKind) : IO Unit := do
  let some stmt := code[index]? | failCase "missing statement"
  if Nested.function p {f with body := some (code.set index {stmt with kind := k})} then
    failCase s!"malformed nested call in {f.name.name} accepted"

private def mutations (p : Program) (branch twice revisit : Func) : IO Unit := do
  let some one := branch.body | failCase "branch body"
  let some (Stmt.mk (.If c (x::yes) no) _ _) := one[0]? | failCase "if structure"
  let some (l,i,_) := BoxOracle.select x.kind | failCase "missing if allocation"
  wrong p branch one 0 (.If c ({x with kind := .Call (some l) (.Fn i) [] []} :: yes) no)
  let some two := twice.body | failCase "switch body"
  let some (Stmt.mk (.Switch arg (arm::arms)) _ _) := two[1]? | failCase "switch structure"
  let y::rest := arm.body | failCase "switch branch"
  let some (dst,j,.Move src) := BoxOracle.select y.kind | failCase "missing switch move"
  let copy := {y with kind := .Call (some dst) (.Fn j) [.Value (.Copy src)] []}
  wrong p twice two 1 (.Switch arg ({arm with body := copy::rest} :: arms))
  let some three := revisit.body | failCase "loop body"
  let some (Stmt.mk (.While hd cond inv dec (z::tail) unroll) _ _) := three[2]? | failCase "loop structure"
  let some (_,id,o) := BoxOracle.select z.kind | failCase "missing loop allocation"
  wrong p revisit three 2 (.While hd cond inv dec ({z with kind := .Call none (.Fn id) [.Value o] []}::tail) unroll)
  let some g := p.fns[j]? | failCase "missing switch intrinsic"
  for bad in [{g with intrinsic := none},{g with body := some []},{g with effects := []}] do
    if Nested.function {p with fns := p.fns.set j bad} twice then failCase "invalid switch declaration accepted"

def main (args : List String) : IO Unit := do
  let [file] := args | failCase "usage: lean --run DataBoxNestedCases.lean box.json"
  let bytes := (← IO.FS.readBinFile file).data.toList
  let some p := decodeAll bytes | failCase "canonical Core required"
  let (branchFn,branch) ← target p "branch"
  let (twiceFn,twice) ← target p "twice"
  let (revisitFn,revisit) ← target p "revisit"
  mutations p branchFn twiceFn revisitFn
  let x := number 42 .U8
  let absent := Value.node .none []
  let present := fun v => Value.node .some [v]
  for go in [false,true] do
    for granted in [false,true] do
      let oracle := fun _ : Nat => granted
      let result := Nested.enter oracle 9 p branch [bit go,x] budget fuel
      complete result (if go && granted then present (boxed 1 x) else absent)
        go.toNat (go && granted).toNat []
  for first in [false,true] do
    for second in [false,true] do
      let oracle := fun i : Nat => if i == 9 then first else second
      let result := Nested.enter oracle 9 p twice [x] budget fuel
      complete result (if first && second then present (boxed 2 (boxed 1 x)) else absent)
        (1 + first.toNat) (first.toNat + (first && second).toNat)
        (if first && !second then [1] else [])
  let all := fun _ : Nat => true
  let alternate := fun i : Nat => i % 2 == 0
  for n in [0,1,12,25] do
    for oracle in [all,fun _ => false,alternate] do
      let grants := ((List.range' 9 n).filter oracle).length
      complete (Nested.enter oracle 9 p revisit [number n .U8] budget fuel)
        (number grants .U8) n grants (List.range' 1 grants).reverse
  let values := [number 12 .U8]
  complete (Nested.entry all 9 bytes revisit values budget fuel) (number 12 .U8)
    12 12 (List.range' 1 12).reverse
  refused (Nested.entry all 9 [] revisit values budget fuel) .invalid
  refused (Nested.enter all 9 p revisit [bit true] budget fuel) .invalid
  refused (Nested.enter all 9 p revisit values ⟨700,0⟩ fuel) .limit
  refused (Nested.enter all 9 p revisit values ⟨23,1⟩ fuel) .limit
  refused (Nested.enter all 9 p revisit values budget 17) .limit
  IO.println "21 nested runs and 14 rejection controls passed"
