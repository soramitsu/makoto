import DataFuelTraceExact

/-! Run the two byte entry points with the same replies and budgets.
    Compare the cut site and tick count as well as successful traces. -/
open Makoto.S1 Raw Full Goal
open HostReserve.Bridge.Stream
set_option autoImplicit false
set_option maxRecDepth 16384

private def fail {α : Type} (what : String) : IO α :=
  throw (IO.userError ("Stream trace " ++ what))

private def obs : HostBox.Obs := fun _ _ => [45]

private def unchanged (m : HostBox.Memory obs) : Bool :=
  m.next == 23 && m.stock == List.range' 1 128 &&
    m.host.world.cursor == 9 && m.host.world.stdout == [45] &&
    m.host.world.stderr == [67] && m.host.world.history == [.time]

private def check (bytes : List UInt8) (first second : Option UInt8) (grant : Bool) : IO Unit := do
  let input := PairRows.Reader.prepend first (PairRows.Reader.prepend second (fun _ => some 19))
  let req : HostBox.Request obs := ⟨6,[],⟨32,2⟩,128,fun _ => grant,23,
    fun _ a => Host.fallback obs a.call a.initial,
    ⟨fun _ => some 38,9,[45],[67],[.time]⟩,input⟩
  let .success plain := run bytes req | fail "ordinary call"
  let .success mixed := HostReserve.entry bytes req | fail "allocator call"
  unless plain.value == mixed.value && plain.state.ticks == mixed.state.ticks &&
      plain.memory.input 0 == mixed.memory.host.calls.input 0 &&
      plain.history.length == mixed.history.length && unchanged mixed.memory &&
      mixed.history.all unchanged do fail "trace or stock"
  for short in [{req with budget := ⟨0,2⟩},{req with budget := ⟨32,0⟩},
      {req with fuel := 1},{req with budget := ⟨plain.state.ticks-1,2⟩}] do
    let .rejected .limit i k := run bytes short | fail "ordinary limit"
    let .rejected .limit j m := HostReserve.entry bytes short | fail "allocator limit"
    unless i == j && k == m do fail "cut location"

def main (args : List String) : IO Unit := do
  for (name,core) in [("octet.json",Cert.Octet.core),("pair.json",PairRows.Reader.core)] do
    let [file] := args.filter (·.endsWith name) | fail ("expected " ++ name)
    let bytes := (← IO.FS.readBinFile file).data.toList
    unless bytes == core do fail ("changed " ++ name)
    for grant in [false,true] do
      for (x,y) in [(none,none),(some 0,some 255),(none,some 5),(some 255,none)] do
        check bytes x y grant
  IO.println "Compared 16 ordinary and allocator traces and 64 matching limit locations."
