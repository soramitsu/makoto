import HostHeapSeriesPackage

/-! Compare the computed time and depth with the actual mixed driver.
    Tamper with each body separately, including the unused entry point. -/
open Makoto.S1 Schema Raw Full HostLive HostReserve.StaticBox.Series
set_option autoImplicit false
set_option maxRecDepth 8192

private def failCase {α : Type} (s : String) : IO α := throw (IO.userError s)
private def obs : HostBox.Obs := fun _ _ => []

private def exercise (p : Schema.Program) (i : Nat) (f : Func) (cost depth : Nat) : IO Unit := do
  let some code := f.body | failCase "missing body"
  unless measure p f == some cost && depthFor code cost == depth do failCase "bounds"
  let args := if f.name.name == "main" then [] else if f.name.name == "lift" then
    [Full.Value.node .none []] else [number 41 .I64]
  for answer in [false,true] do
    for d in [1,2,3] do
      for t in [0,cost-1,cost,cost+1] do
        for fuel in [cost-1,cost,cost+3] do
          let req : HostBox.Request obs := ⟨i,args,⟨t,d⟩,fuel,fun _ => answer,23,
            (fun _ a => Host.fallback obs a.call a.initial),Effects.World.finite [],Calls.noInput⟩
          let ready := depth ≤ d && cost ≤ t && cost ≤ fuel
          match HostReserve.enter p req with
          | .success out =>
            unless ready && out.state.ticks == cost && out.memory.next + 1 == 23 + code.length do
              failCase "unexpected completion"
          | .rejected .limit .. => if ready then failCase "unexpected limit"
          | .rejected .. => failCase "unexpected fault"

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected Core"
  let bs := (← IO.FS.readBinFile path).data.toList
  let some p := verify bs | failCase "package"
  let mut count := 0
  for (f,i) in p.fns.zipIdx do
    if f.body.isSome then
      let (cost,depth) ← match f.name.name with
        | "wrap" | "lift" => pure (2,1)
        | "chain" => pure (9,2)
        | "main" => pure (1,1)
        | _ => failCase "unexpected definition"
      exercise p i f cost depth
      let some builtin := p.fns.find? fun g => !g.ensures.isEmpty | failCase "missing clauses"
      for bad in [{f with body := some []},{f with ensures := builtin.ensures},
          {f with requires := builtin.ensures}] do
        if accepts {p with fns := p.fns.set i bad} then failCase "unchecked definition"
      count := count + 1
  unless count == 4 && (verify (bs ++ [0])).isNone && (verify bs.tail).isNone do failCase "bytes"
  IO.println "Chain package, 4 bodies, 288 budget checks, 12 edits and 2 byte changes rejected"
