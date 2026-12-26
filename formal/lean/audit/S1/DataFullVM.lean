import DataFullRun

/-! Compare the extended interpreter with recorded executions of the Rust
    interpreter. Box names never leave this file. Every other part of a
    result, a fault site and a tick count is compared exactly. -/
open Makoto.S1 NativeProof CoreJson Schema Raw Full

private def types : List (String × IntTy) :=
  [("U8",.U8),("U16",.U16),("U32",.U32),("U64",.U64),("Usize",.Usize),("I8",.I8),
   ("I16",.I16),("I32",.I32),("I64",.I64),("U128",.U128),("I128",.I128)]

/-- Each box in the input receives the next free name. -/
private def input : J → StateT Nat Option Value
  | .arr [.nat 0] => return unit
  | .arr [.nat 1,.bool b] => return bit b
  | .arr [.nat 2,.str n,.str t] => do return number (← n.toInt?) (← types.lookup t)
  | .arr [.nat 3,.nat i,.arr xs] => return .node (.record i) (← xs.mapM input)
  | .arr [.nat 4,.arr xs] => return .node .array (← xs.mapM input)
  | .arr [.nat 5,x] => do
    let i ← get
    set (i+1)
    return boxed i (← input x)
  | .arr [.nat 6] => return .node .none []
  | .arr [.nat 7,x] => return .node .some [← input x]
  | .arr [.nat 8,.nat t,.nat k,.arr xs] => return .node (.variant t k) (← xs.mapM input)
  | _ => failure

private def anonymous : Value → Value
  | .node k xs => .node (match k with | .box _ => .box 0 | k => k) (xs.map anonymous)

private def word : Fault → String
  | .bounds => "bounds" | .overflow => "overflow" | .divZero => "div_zero" | .shift => "shift"
  | .variant => "variant" | .unreachable => "unreachable" | .limit => "limit"
  | .invalid => "invalid" | .trapped => "trapped"

private def describe : Outcome Window Store Value Fault → String
  | .success out => s!"returned in {out.state.ticks} steps"
  | .rejected why i n => s!"{word why} at {i} in {n} steps"

/-- The recorded result, or an explanation. -/
private def matched (kind : String) (answer : J) (ticks : Nat) :
    Outcome Window Store Value Fault → Option Bool
  | .success out => do
    let (v,_) ← (input answer).run 0
    return kind == "return" && same (anonymous v) (anonymous out.value) && out.state.ticks == ticks
  | .rejected why i n => match answer with
    | .nat j => some (kind == word why && ticks == n && (kind == "limit" || i == j))
    | _ => some false

private def fail {α : Type} (s : String) : IO α := throw (IO.userError s)

private def file (path : System.FilePath) : IO J := do
  let some (j,[]) := CoreJson.read 100000 (← IO.FS.readFile path).toList | fail s!"JSON {path}"
  return j

private def program (folder : System.FilePath) (name : String) : IO Program := do
  let some p := Raw.decode (← IO.FS.readBinFile (folder/(name ++ ".json"))).data.toList |
    fail s!"Core {name}"
  return p

/-- A different answer of the same form. -/
private def altered : J → J
  | .nat n => .nat (n+1)
  | .arr [.nat 0] => .arr [.nat 6]
  | .arr [.nat 1,.bool b] => .arr [.nat 1,.bool !b]
  | .arr [.nat 2,.str n,t] => .arr [.nat 2,.str (toString ((n.toInt?.getD 0)+1)),t]
  | .arr [.nat 6] => .arr [.nat 0]
  | .arr [.nat 5,x] => .arr [.nat 5,altered x]
  | .arr [.nat 7,x] => .arr [.nat 7,altered x]
  | .arr [.nat 4,.arr xs] => .arr [.nat 4,.arr (.arr [.nat 0]::xs)]
  | .arr [.nat 3,.nat i,xs] => .arr [.nat 3,.nat (i+1),xs]
  | .arr [.nat 8,t,.nat k,xs] => .arr [.nat 8,t,.nat (k+1),xs]
  | j => j

private def replay (folder : System.FilePath) (name : String) : IO (String × Nat) := do
  let p ← program folder name
  let .arr groups ← file (folder/(name ++ ".runs")) | fail name
  let mut returns := 0
  let mut faults := 0
  let mut limits := 0
  let mut retired := 0
  let mut returned := 0
  let mut controls := 0
  let mut ticks := 0
  for group in groups do
    let .arr [.nat fid,.nat steps,.arr rows] := group | fail s!"group {name}"
    let b := Budget.mk steps 128
    for row in rows do
      let .arr [.arr inputs,.str kind,answer,.nat n,.arr []] := row | fail s!"row {name}"
      let some (args,boxes) := (inputs.mapM input).run 0 | fail s!"arguments {name}"
      let out := enter p fid args b 60000
      unless matched kind answer n out == some true do
        fail s!"{name} function {fid}: Rust {kind} in {n} steps, Lean {describe out}"
      if matched kind (altered answer) n out == some true && kind != "limit" ||
          matched kind answer (n+1) out == some true then
        fail s!"{name}: accepted an altered answer"
      controls := controls + (if kind == "limit" then 1 else 2)
      ticks := ticks+n
      match out with
      | .success out =>
        returns := returns+1
        let ids := out.memory.retired ++ out.value.owners
        unless ids.length == boxes && ids.Nodup && ids.all (· < boxes) do
          fail s!"{name}: lost or repeated box"
        retired := retired + out.memory.retired.length
        returned := returned + out.value.owners.length
        if boxes > 1 then
          let clash := args.map fun v => anonymous v
          unless describe (enter p fid clash b 60000) == "invalid at 0 in 0 steps" do
            fail s!"{name}: accepted a repeated box name"
          controls := controls+1
      | .rejected .limit .. => limits := limits+1
      | .rejected .. => faults := faults+1
  return (s!"{name} {returns} returns {faults} faults {limits} limits {ticks} ticks {retired} retired {returned} returned {controls} controls",
    returns+faults+limits)

/-- Programs that the validator refuses are only described. They do not
    count as agreement. -/
private def refused (folder : System.FilePath) (name : String) : IO String := do
  let .arr [.arr codes,.arr groups] ← file (folder/(name ++ ".refused")) | fail name
  let codes := codes.filterMap fun | .str s => some s | _ => none
  let some p := Raw.decode (← IO.FS.readBinFile (folder/(name ++ ".json"))).data.toList |
    return s!"{name} refused by {" ".intercalate codes}, Lean alone: unreadable"
  let mut seen := []
  for group in groups do
    let .arr [.nat fid,.arr rows] := group | fail s!"group {name}"
    for row in rows do
      let .arr inputs := row | fail s!"row {name}"
      let some (args,_) := (inputs.mapM input).run 0 | fail s!"arguments {name}"
      seen := match enter p fid args ⟨5000,128⟩ 60000 with
        | .success _ => "returned" :: seen
        | .rejected why .. => word why :: seen
  return s!"{name} refused by {" ".intercalate codes}, Lean alone: {" ".intercalate seen.reverse}"

private def every (args : List String) : IO Unit := do
  let [folder] := args | fail "expected folder"
  let folder := System.FilePath.mk folder
  let files := (← folder.readDir).toList.map (·.fileName)
  let names (ext : String) := (files.filterMap fun f =>
    if f.endsWith ext then some (f.dropEnd ext.length).toString else none).mergeSort
  let mut total := 0
  for name in names ".runs" do
    let (line,n) ← replay folder name
    IO.println line
    total := total+n
  for name in names ".refused" do IO.println (← refused folder name)
  IO.println s!"Matched {total} executions."

/-- The byte reader recurses once per byte, so it needs the large stack of a
    dedicated thread. -/
def main (args : List String) : IO Unit := do
  IO.ofExcept (← IO.wait (← IO.asTask (every args) .dedicated))
