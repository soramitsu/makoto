import DataBoxOracleOwners

/- Runtime controls on the canonical compiler fixture in data_box_oracle.md. -/
open Makoto.S1 Schema Raw Full BoxOracle

private def failCase {α : Type} (s : String) : IO α := throw (IO.userError s)

private def target (p : Program) (name : String) : IO (Func × Nat) := do
  let some pair := p.fns.zipIdx.find? (fun (f,_) => f.name.modName == "main" && f.name.name == name)
    | failCase s!"missing {name}"
  unless BoxOracle.function p pair.1 do failCase s!"static refusal of {name}"
  return pair

private def chain : Value → Option (List Kind)
  | .node k [] => some [k]
  | .node k [v] => (chain v).map (k :: ·)
  | _ => none
termination_by v => sizeOf v

private def budget : Budget := ⟨100,1⟩

private def checkAnswer (r : BoxOracle.Result) (label : String) (expected : List Kind)
    (next : Nat) (retired : List Nat) : IO Unit := do
  match r with
  | .rejected why site ticks => failCase s!"{label} rejected {reprStr why} at {site} after {ticks}"
  | .success out =>
    unless chain out.value == some expected && out.memory.next == next &&
        out.memory.store.ids.isEmpty && out.memory.store.retired == retired do
      failCase s!"{label} wrong value or inventory; next {out.memory.next}, retired {out.memory.store.retired}"

private def expectFault (r : BoxOracle.Result) (want : Fault) : IO Unit := do
  let .rejected why _ _ := r | failCase "expected refusal"
  unless why == want do failCase s!"expected {reprStr want}, got {reprStr why}"

private def controls (p : Program) (f : Func) (id : Nat) (x : Value) : IO Unit := do
  let some (stmt::rest) := f.body | failCase "empty function"
  let some (l,i,_) := BoxOracle.select stmt.kind | failCase "no allocation call"
  let some g := p.fns[i]? | failCase "no allocation intrinsic"
  let replace := fun k => { f with body := some ({stmt with kind := k}::rest) }
  for bad in [{f with effects := []},
      replace (.Call (some l) (.Fn i) [.Value (.Copy 0)] []),
      replace (.Call none (.Fn i) [.Value (.Move 0)] []),
      replace (.Call (some 0) (.Fn i) [.Value (.Move 0)] []),
      replace (.Call (some l) (.Fn i) [] [])] do
    if BoxOracle.function p bad then failCase "bad call accepted"
  for bad in [{g with intrinsic := none},{g with body := some []},{g with ret := .Unit},
      {g with effects := []},{g with params := []},{g with isPublic := false}] do
    if BoxOracle.function {p with fns := p.fns.set i bad} f then failCase "bad intrinsic accepted"
  let run := fun arg b fuel => BoxOracle.enter (fun _ => true) 9 p id [arg] b fuel
  expectFault (run (number 42 .U8) budget 100) .invalid
  expectFault (run x ⟨100,0⟩ 100) .limit
  expectFault (run x ⟨0,1⟩ 100) .limit
  expectFault (run x ⟨1,1⟩ 100) .limit
  expectFault (run x budget 0) .limit
  expectFault (run x budget 1) .limit

def main (args : List String) : IO Unit := do
  let [file] := args | failCase "usage: lean --run DataBoxOracleCases.lean box.json"
  let bytes := (← IO.FS.readBinFile file).data.toList
  let some p := decodeAll bytes | failCase "canonical Core required"
  let (_,make) ← target p "make"
  let (nestFn,nest) ← target p "nest"
  let (_,twice) ← target p "twice"
  let (_,inspect) ← target p "inspect"
  let x := number 42 .U8
  let y := boxed 12 x
  controls p nestFn nest y
  expectFault (BoxOracle.entry (fun _ => true) 9 [] make [x] budget 100) .invalid
  for first in [true,false] do
    let oracle := fun i => (i == 9) == first
    let v : List Kind := if first then [.some,.box 1,.number 42 .U8] else [.none]
    checkAnswer (BoxOracle.entry oracle 9 bytes make [x] budget 100) "make" v 10 []
    checkAnswer (BoxOracle.enter oracle 9 p nest [y] budget 100) "nest"
        (if first then [.some,.box 13,.box 12,.number 42 .U8] else [.none]) 10 (if first then [] else [12])
    checkAnswer (BoxOracle.enter oracle 9 p inspect [x] budget 100) "inspect"
        [.number (if first then 42 else 77) .U8] 10 (if first then [1] else [])
    for second in [true,false] do
      let both := fun i => if i == 9 then first else if i == 10 then second else !second
      checkAnswer (BoxOracle.enter both 9 p twice [x] budget 100) "twice"
          (if second then .some :: .box (if first then 2 else 1) :: v else [.none]) 11
          (if first && !second then [1] else [])
  IO.println "box_try_new: 10 runs, malformed code, bad inputs and budget controls OK"
