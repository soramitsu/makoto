import DataFuelBudgets

/-! Exercise the resource comparison at the observed costs and
    independently vary steps, available stack and driver fuel. -/
open Makoto.S1 Raw Full Goal
set_option autoImplicit false
set_option maxRecDepth 16384

private def fail {α : Type} (what : String) : IO α :=
  throw (IO.userError ("Reader budget " ++ what))

private def obs : HostBox.Obs := fun _ _ => []

private def request (input : Calls.Oracle) (b : Budget) (n : Nat) : HostBox.Request obs :=
  ⟨6,[],b,n,fun _ => true,7,fun _ a => Host.fallback obs a.call a.initial,
    Effects.World.finite [],input⟩

private def compare (p : Schema.Program) (input : Calls.Oracle) : IO Unit := do
  let ordinary := fun b n => Calls.enter p 6 [] b n input
  let mixed := fun b n => HostReserve.enter p (request input b n)
  let .success ref := ordinary ⟨32,2⟩ 128 | fail "reference"
  let ticks := ref.state.ticks
  let count := ref.history.length
  let depth := (ref.history.map fun s => s.saved.length+1).foldl Nat.max 1
  for (d,t,n) in [(depth,ticks,count),(9,ticks,count),(depth,512,count),
      (depth,ticks,300),(9,512,300)] do
    let .success out := ordinary ⟨t,d⟩ n | fail "larger call"
    let .success host := mixed ⟨t,d⟩ n | fail "larger allocator call"
    unless out.value == ref.value && host.value == ref.value &&
        out.state.ticks == ticks && host.state.ticks == ticks &&
        out.history.length == count && host.history.length == count do fail "cost or result"
    for ((x,y),z) in (ref.history.zip out.history).zip host.history do
      let r := z.host.calls
      unless y.room + 2 == x.room + d && y.room == r.room &&
          x.saved.length == y.saved.length && x.saved.length == r.saved.length &&
          x.live.store.locals == y.live.store.locals && x.live.store.locals == r.live.store.locals &&
          x.input 0 == y.input 0 && x.input 0 == r.input 0 do fail "history"
  for (d,t,n) in [(depth-1,512,300),(9,ticks-1,300),(9,512,count-1)] do
    let .rejected .limit i k := ordinary ⟨t,d⟩ n | fail "missed call cutoff"
    let .rejected .limit j m := mixed ⟨t,d⟩ n | fail "missed allocator cutoff"
    unless i == j && k == m do fail "cutoff location"

def main (args : List String) : IO Unit := do
  for (name,core) in [("octet.json",Cert.Octet.core),("pair.json",PairRows.Reader.core)] do
    let [file] := args.filter (·.endsWith name) | fail ("expected " ++ name)
    let bytes := (← IO.FS.readBinFile file).data.toList
    unless bytes == core do fail ("changed " ++ name)
    let some p := Subset.readCore bytes | fail "Core"
    for (x,y) in [(none,none),(none,some 255),(some 0,none),(some 1,some 127),
        (some 254,some 7),(some 255,some 0),(some 255,none)] do
      compare p (PairRows.Reader.prepend x (PairRows.Reader.prepend y (fun _ => some 39)))
  IO.println "Compared 70 successful histories and 42 cutoffs across both interpreters."
