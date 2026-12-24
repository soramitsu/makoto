import DataBridge

open Makoto.S1 NativeProof CoreJson Schema Raw Data

private def input : Nat → J → Option Value
  | 0,_ => none
  | _+1,.arr [.nat 0,.nat x] => some (number x .U8)
  | _+1,.arr [.nat 1,.nat x] => some (number x .Usize)
  | _+1,.arr [.nat 2,.bool x] => some (bit x)
  | n+1,.arr [.nat 3,.nat i,x] => boxed i <$> input n x
  | n+1,.arr [.nat 4,.nat i,.arr xs] => Value.node (.record i) <$> xs.mapM (input n)
  | n+1,.arr [.nat 5,.arr xs] => Value.node .array <$> xs.mapM (input n)
  | _,_ => none

private def agrees (kind : String) (result ticks : Nat) : Observation → Bool
  | .ok (state,_,v,_,_) =>
    match v with
    | .node (.number x .U8) [] => kind == "byte" && result == x && state.ticks == ticks
    | _ => false
  | .error (why,i,n) => (kind == "invalid" &&
      (why == .invalid || why == .overflow || why == .bounds)) ||
    (((kind == "overflow" && why == .overflow) || (kind == "bounds" && why == .bounds)) &&
      result == i && ticks == n)

private def compareResult (kind : String) (result ticks : Nat) (out : Outcome) : Bool :=
  agrees kind result ticks (project out)

private def describe : Outcome → String
  | .success out => s!"returned in {out.state.ticks} steps"
  | .rejected why i n => s!"{repr why} at {i} in {n} steps"

private def returned : Outcome → Bool
  | .success _ => true
  | _ => false

private def inspect (folder : System.FilePath) (name : String) : IO Unit := do
  let bytes := (← IO.FS.readBinFile (folder/(name ++ ".json"))).data.toList
  let some p := Raw.decode bytes | throw (IO.userError s!"Core {name}")
  let some (.arr [.nat fid,.arr rows]) :=
    Raw.json (← IO.FS.readBinFile (folder/(name ++ ".runs"))).data.toList |
      throw (IO.userError s!"observations {name}")
  let b := Budget.mk 5000 128
  let mut count := 0
  let mut valueChecks := 0
  let mut positive := 0
  let mut bad := 0
  let mut earlier := 0
  let mut faults := 0
  let mut owners := 0
  for item in rows do
    let .arr [.arr inputs,.str kind,.nat result,.nat ticks,.arr []] := item |
      throw (IO.userError "bad row")
    let some args := inputs.mapM (input 64) | throw (IO.userError "bad value")
    let some f := p.fns[fid]? | throw (IO.userError "statement entry")
    let some c := beginAt source p fid | throw (IO.userError "suffix entry")
    let some s := Data.init p f args | throw (IO.userError "initial values")
    let suffix := execute p f b 6000 c s
    unless agrees kind result ticks suffix do
      throw (IO.userError s!"suffix {name} {count}")
    let actual := enter p fid args b 6000
    unless compareResult kind result ticks actual do
      throw (IO.userError s!"{name} {count} {kind} {result} {ticks}, got {describe actual}")
    if kind == "invalid" then
      bad := bad+1
      match actual with
      | .rejected .invalid .. => pure ()
      | .rejected .bounds .. =>
        unless name == "unproven" do throw (IO.userError "unexpected earlier bounds fault")
        earlier := earlier+1
      | .rejected .overflow .. =>
        unless name == "missing" do throw (IO.userError "unexpected earlier overflow fault")
        earlier := earlier+1
      | _ => throw (IO.userError "invalid result")
    else
      if compareResult kind (result+1) ticks actual || compareResult kind result (ticks+1) actual then
        throw (IO.userError "accepted altered result")
      valueChecks := valueChecks+2
      match actual with
      | .success out =>
        if count == 0 then
          unless returned (entry bytes fid args b 6000) do throw (IO.userError "byte entry")
          if returned (entry (bytes ++ [0]) fid args b 6000) ||
            returned (enter p fid args b 0) || returned (enter p fid [] b 6000) ||
            returned (enter p fid args ⟨0,128⟩ 6000) then
            throw (IO.userError "accepted malformed bytes, arguments or budget")
          valueChecks := valueChecks+4
        positive := positive+1
        owners := owners + out.memory.retired.length
        if name == "fields" || name == "whole" then
          let [original,_,flag] := args | throw (IO.userError "fields arity")
          let .node (.bit side) [] := flag | throw (IO.userError "side")
          let i := if side then 0 else 1
          let order := if name == "fields" then [1-i,2,i] else if side then [2,1,0] else [0,2,1]
          unless out.memory.retired == order do throw (IO.userError "wrong retirement")
          let conflict := [original,boxed 0 (number 1 .U8),flag]
          if (Data.init p f conflict).isSome then throw (IO.userError "duplicate owner")
          valueChecks := valueChecks+1
      | .rejected .. => faults := faults+1
    count := count+1
  IO.println s!"{name} {positive} returns {faults} faults {bad} invalid inputs {earlier} earlier faults {owners} owners {valueChecks} controls"

def main (args : List String) : IO Unit := do
  let [folder] := args | throw (IO.userError "expected folder")
  let files ← (System.FilePath.mk folder).readDir
  let names := (files.toList.filterMap fun f =>
    if f.fileName.endsWith ".runs" then some (f.fileName.dropEnd 5).toString else none).mergeSort
  for name in names do inspect folder name
