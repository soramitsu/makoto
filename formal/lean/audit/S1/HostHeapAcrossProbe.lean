import HostHeapAcrossEntry

/-! A real owner remains parked in the outermost caller while a
    four-level call chain moves its payload through four more draws. -/
open Makoto.S1 Schema Raw Full HostLive HostReserve
open StaticBox.Across (measure)
set_option autoImplicit false
set_option maxRecDepth 4096

private def failCase {α : Type} (s : String) : IO α := throw (IO.userError s)
private def observe : HostBox.Obs := fun _ _ => []

private def testPath (bytes : List UInt8) (p : Schema.Program) (n : Int) (answers : List Bool) :
    IO Unit := do
  let a : HostBox.Request observe :=
    ⟨8,[number n .I64],⟨14,4⟩,14,(fun i => if i < 17 then false else answers[i-17]?.getD false),17,
      (fun _ site => Host.fallback observe site.call site.initial),Effects.World.finite [],Calls.noInput⟩
  let spare : Full.Value := if answers.headD false then
    .node .some [.node (.box 1) [number n .I64]] else .node .none []
  for extra in [0,7] do
    let input := {a with fuel := 14+extra}
    let result := if n == 0 && extra == 0 then HostReserve.entry bytes input else HostReserve.enter p input
    let .success out := result | failCase "entry"
    let mut payload := number n .I64
    let mut issued := spare.owners.length
    let mut retired : List Nat := []
    for (allow,offset) in (answers.drop 1).zip [3,6,7,9] do
      if allow then
        issued := issued+1
        payload := .node .some [.node (.box issued) [payload]]
      else
        retired := payload.owners ++ retired
        payload := .node .none []
      let some cut := out.history[offset]? | failCase "cut"
      let calls := cut.host.calls
      let some root := calls.saved.getLast? | failCase "missing caller"
      let dst := if offset == 3 || offset == 6 then 1 else 2
      let depth := if offset == 3 then 1 else if offset == 9 then 2 else 3
      unless calls.saved.length == depth && root.fid == 8 && root.store.locals[2]? == some spare &&
          cut.stock == List.range' (1+issued) (14+extra-issued) &&
          calls.live.store.retired == retired && calls.live.store.locals[dst]? == some payload &&
          (Calls.engine.books calls).mergeSort == List.range' 1 issued do
        failCase s!"draw {n} {answers} at step {offset}"
    unless out.state.ticks == 14 && out.history.length == 14 && out.state.saved.isEmpty &&
        out.memory.host.calls.saved.isEmpty && out.memory.host.calls.room == 3 &&
        out.memory.next == 22 && out.memory.stock == List.range' (1+issued) (14+extra-issued) &&
        out.memory.host.calls.live.store.retired == spare.owners ++ retired && out.value == payload do
      failCase s!"wrong result {n} {answers}"
  for small in [{a with budget := ⟨13,4⟩},{a with budget := ⟨14,3⟩},{a with fuel := 13}] do
    let .rejected .limit _ _ := HostReserve.enter p small | failCase "short budget"

def main (args : List String) : IO Unit := do
  let [file] := args | failCase "expected deep call Core"
  let bytes := (← IO.FS.readBinFile file).data.toList
  let some p := decodeAll bytes | failCase "decode"
  let some f := p.fns[8]? | failCase "missing caller"
  let some cost := measure p f 8 | failCase "static check"
  unless f.name.name == "deep" && cost.ticks == 14 && cost.draws == 5 && cost.depth == 4 &&
      (measure p f 7).isNone do failCase "static cost"
  let some g := p.fns[5]? | failCase "missing pair"
  let some [a,b,c] := g.body | failCase "pair"
  let some [u,v,w,x,y] := f.body | failCase "deep"
  let edits := [(5,{g with body := none}), (5,{g with body := some [a,b]}),
    (5,{g with body := some [a,a,b,c]}), (5,{g with body := some [b,a,c]}),
    (5,{g with body := some [a,b,{c with kind := .Return none}]}),
    (5,{g with body := some [a,c]}), (8,{f with body := some [u,v,w,y]}),
    (8,{f with body := some [u,w,x,y]}), (8,{f with body := some [u,v,w,x,x,y]}),
    (8,{f with body := some [u,v,w,x,{y with kind := .Return none}]})]
  for ((i,changed),j) in edits.zipIdx do
    let program := {p with fns := p.fns.set i changed}
    let some root := program.fns[8]? | failCase "missing root"
    if (measure program root 16).isSome then failCase s!"edit {j}"
  let values : List Int := [-9223372036854775808,-1,0,41,9223372036854775807]
  for n in values do
    for mask in List.range 32 do
      testPath bytes p n ((List.range 5).map fun i => mask.testBit i)
  IO.println "Deep calls, 160 paths, 320 runs, 1280 nested draw checks, 480 short budgets and 10 edits refused"
