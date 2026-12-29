import HostHeapSeriesWhole

/-! Compare the byte driver with an independent fold over the four
    decisions. Refusal retires the owners currently in the payload. -/
open Makoto.S1 Schema Raw Full HostLive HostReserve
set_option autoImplicit false
set_option maxRecDepth 4096

private def failCase {α : Type} (s : String) : IO α := throw (IO.userError s)
private def observe : HostBox.Obs := fun _ _ => []

private def testPath (bytes : List UInt8) (n : Int) (answers : List Bool) : IO Unit := do
  let a : HostBox.Request observe :=
    ⟨7,[number n .I64],⟨9,2⟩,9,(fun i => if i < 17 then false else answers[i-17]?.getD false),17,
      (fun _ site => Host.fallback observe site.call site.initial),Effects.World.finite [],Calls.noInput⟩
  let mut payload := number n .I64
  let mut issued := 0
  let mut retired : List Nat := []
  for allow in answers do
    if allow then
      issued := issued+1
      payload := .node .some [.node (.box issued) [payload]]
    else
      retired := payload.owners ++ retired
      payload := .node .none []
  for extra in [0,7] do
    let input := {a with fuel := 9+extra}
    let .success out := HostReserve.entry bytes input | failCase "entry"
    unless out.state.ticks == 9 && out.history.length == 9 && out.state.saved.isEmpty &&
        out.memory.host.calls.saved.isEmpty && out.memory.host.calls.room == 1 &&
        out.memory.next == 21 && out.memory.stock == List.range' (1+issued) (9+extra-issued) &&
        out.memory.host.calls.live.store.retired == retired && out.value == payload do
      failCase s!"wrong result {n} {answers}"
  for small in [{a with budget := ⟨8,2⟩},{a with budget := ⟨9,1⟩},{a with fuel := 8}] do
    let .rejected .limit _ _ := HostReserve.entry bytes small | failCase "short budget"

def main (args : List String) : IO Unit := do
  let [file] := args | failCase "expected chain Core file"
  let bytes := (← IO.FS.readBinFile file).data.toList
  let some p := decodeAll bytes | failCase "decode"
  let some f := p.fns[7]? | failCase "entry"
  let some [a,b,c,d,e] := f.body | failCase "four allocations and return"
  unless f.name.name == "chain" && StaticBox.Series.measure p f == some 9 do
    failCase "static cost"
  let edits := [[a,b,c,d],[a,b,c,d,e,e],[b,a,c,d,e],[a,b,c,e],[a,c,b,d,e],
    [a,b,c,c,e],[a,b,c,d,{e with kind := .Return none}],[],[a,e]]
  for (bad,i) in edits.zipIdx do
    let changed := {f with body := some bad}
    let program := {p with fns := p.fns.set 7 changed}
    if (StaticBox.Series.measure program changed).isSome then failCase s!"edit {i}"
  let values : List Int := [-9223372036854775808,-1,0,41,9223372036854775807]
  for n in values do
    for mask in List.range 16 do
      testPath bytes n ((List.range 4).map fun i => mask.testBit i)
  IO.println "Series, 80 paths, 160 complete runs, 240 short budgets and 9 edits refused"
