import HostProjectedOptionPackage

/-! Use the original declaration and its named option arms. Replay
    both outcomes on all four bodies. Exercise the guarded divisor,
    the absence range and the recursively defined port value. -/
open Makoto.S1 Schema Raw Full HostReserve.Projected
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
set_option autoImplicit false
set_option maxRecDepth 65536

private def bad {α : Type} (msg : String) : IO α := throw (IO.userError msg)

private def check (dir : System.FilePath) (name : String) (route : Route)
    (i count : Nat) (before after : String) : IO Schema.Program := do
  let core := (← IO.FS.readBinFile (dir / (name ++ ".json"))).data.toList
  let observer ← IO.FS.readBinFile (dir / (name ++ ".ukehi"))
  let some (p,f,gs) := OptionCases.verify core observer.data.toList route i | bad s!"{name} {i}"
  unless gs.length == count && (Applied.questions p i f).isNone &&
      gs.all (fun g => g.closed p && decide (g.cls = .specWf) && g.site.isNone) do
    bad s!"declaration {name} {i}"
  let some text := String.fromUTF8? observer | bad "observer text"
  let changed := text.replace before after
  if changed == text || (OptionCases.verify core changed.toUTF8.data.toList route i).isSome then
    bad s!"{name} edit {before}"
  let [c] := f.ensures | bad "postcondition"
  let .Match value [⟨.Some (some b),yes⟩,no] := c.prop.kind | bad "option"
  let found : SpecArm := ⟨.Some (some {b with ty := .Bool}),yes⟩
  let edited := {c.prop with kind := .Match value [found,no]}
  if (OptionCases.emit p {f with ensures := [{c with prop := edited}]}).isSome then
    bad "wrong payload type"
  if (OptionCases.emit p {f with ret := .Option .Bool}).isSome then bad "wrong result"
  return p

private def obs : HostBox.Obs := fun _ _ => []

private def run (p : Schema.Program) (fid : Nat) (args : List Full.Value)
    (value : Full.Value)  : IO Unit := do
  let req : HostBox.Request obs :=
    ⟨fid,args,⟨1024,64⟩,1024,fun _ => true,17,(fun _ a => Host.fallback obs a.call a.initial),
      Effects.World.finite [],Calls.noInput⟩
  let .rejected .limit _ _ := HostReserve.enter p {req with fuel := 0} | bad "short fuel"
  let .success out := HostReserve.enter p req | bad s!"run {p.package} {fid}"
  unless out.value == value do bad s!"{p.package} returned value {fid}"

private def list (t : IntTy) (xs : List Int) := Full.Value.node .array (xs.map (number · t))

private def found (n : Int) (t : IntTy) := Full.Value.node .some [number n t]
private def absent := Full.Value.node .none []

def main (args : List String) : IO Unit := do
  let [root] := args | bad "input directory"
  let quot ← check root "divrem" (.ordinary (.defined .divrem)) 9 1
    ("((fn divrem.defined) v0 v1)] (ne v1 i0)") ("((fn divrem.defined) v0 v1)] (ne v0 i0)")
  let rem ← check root "divrem" (.ordinary (.defined .divrem)) 10 1
    "b0_r:Int" "b1_r:Int"
  let some divisor := quot.specFns[2]? | bad "quotient definition"
  let some caller := quot.fns[9]? | bad "quotient caller"
  let edited := {quot with specFns := quot.specFns.set 2 {divisor with requires := []}}
  if (OptionCases.emit edited caller).isSome then bad "missing divisor guard"
  let signed := fun x y => [number x .I32,number y .I32]
  run quot 9 (signed (-19) 5) (found (-3) .I32)
  run rem 10 (signed (-19) 5) (found (-4) .I32)
  run quot 9 (signed 1 0) absent
  run rem 10 (signed (-2147483648) (-1)) absent
  let search ← check root "search" (.ordinary (.defined .search)) 10 2
    "(eq (Option.isSome v2) f)" "(eq (Option.isSome v2) t)"
  let sorted := list .U32 [2,4,9]
  run search 10 [sorted,number 4 .U32] (found 1 .Usize)
  run search 10 [sorted,number 7 .U32] absent
  run search 10 [list .U32 [],number 0 .U32] absent
  let echo ← check root "echo" .parent 17 0
    "((fn echo.decimal) v0 (Makoto.Seq.len v0))" "((fn echo.decimal) v0 i0)"
  run echo 17 [list .U8 [52,52,51]] (found 443 .U16)
  run echo 17 [list .U8 [48]] absent
  run echo 17 [list .U8 [54,53,53,51,54]] absent
  IO.println "Checked both option arms on Divrem quot and rem, binary search and Echo parse_port."
  IO.println "Matched four duties, ten returns and ten fuel limits. Rejected four observer and nine source edits."
