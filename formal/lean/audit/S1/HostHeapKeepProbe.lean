import HostHeapKeepPackage

/-! Pin the nonempty result equality and check its interpretation at
    signed endpoints under success and refusal of the allocation. -/
open Makoto.S1 Schema Raw Full HostBox
open HostReserve.StaticBox
set_option autoImplicit false
set_option maxRecDepth 8192

private def failCase {α : Type} (s : String) : IO α := throw (IO.userError s)
private def obs : Obs := fun _ _ => []
private def tape : HostLive.Machine.Tape obs := fun _ a => Host.fallback obs a.call a.initial

private def trial (p : Schema.Program) (n : Int) (grant : Bool) : IO Unit := do
  let input : Request obs :=
    ⟨5,[number n .I64],⟨4,1⟩,4,fun _ => grant,3,tape,Effects.World.finite [],Calls.noInput⟩
  let .success out := HostReserve.enter p input | failCase "copy result"
  let s := out.memory.host.calls.live.store
  unless out.value == number n .I64 && s.locals[0]? == some (number n .I64) &&
      s.retired == (if grant then [1] else []) && out.memory.next == 4 &&
      out.state.ticks == 4 && out.history.length == 4 do failCase "returned parameter"
  let .rejected .limit .. := HostReserve.enter p {input with budget := ⟨3,1⟩}
    | failCase "step limit"
  let .rejected .limit .. := HostReserve.enter p {input with fuel := 3}
    | failCase "fuel limit"

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected contract Core"
  let bytes := (← IO.FS.readBinFile path).data.toList
  let some p := Keep.verify bytes | failCase "source package"
  let some f := p.fns[5]? | failCase "keep"
  let some [x,y,z,ret] := f.body | failCase "copy body"
  let [claim] := f.ensures | failCase "one postcondition"
  let .Binary .Eq lhs rhs := claim.prop.kind | failCase "equality"
  unless Keep.checked p f [x,y,z,ret] && Keep.equality 0 .I64 claim &&
      Keep.bounds p f [x,y,z,ret] == some (1,4) do failCase "contract route"
  for n in [-(2^63 : Int),-1,0,1,2^63-1] do
    for yes in [true,false] do trial p n yes
  let accepts := fun g => Keep.accepts {p with fns := p.fns.set 5 g}
  for kind in [SpecKind.Binary .Ne lhs rhs,.Binary .Eq lhs {rhs with kind := .Local 1},
      .Binary .Eq {lhs with ty := .Int .U64} rhs,.Binary .Eq lhs {rhs with kind := .Int "0"}] do
    let wrong := {claim with prop := {claim.prop with kind := kind}}
    if accepts {f with ensures := [wrong]} || accepts {f with ensures := [claim,wrong]} then
      failCase "false or mismatched clause"
  for code in [[x,y,z,{ret with kind := .Return (some (.Copy 1))}],
      [x,y,z,{ret with kind := .Return (some (.Move 0))}],[y,z,ret],[x,z,y,ret]] do
    if accepts {f with body := some code} then failCase "invalid computation"
  IO.println "Allocation contract, 10 integer returns, 20 cutoffs, 8 clause and 4 body mutations rejected"
