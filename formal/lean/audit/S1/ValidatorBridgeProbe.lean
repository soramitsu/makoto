import ValidatorBridgePackage
import DataSubsetCert

/-! Check every released function graph and turn each distinct edge
    between different functions into a two-edge cycle. In these controls
    only the call graph is checked. Other validators may also reject
    the new body. -/
open Makoto.S1 Schema Raw.Full.Goal ValidatorBridge
set_option autoImplicit false

private def failProbe {α : Type} (msg : String) : IO α := throw (IO.userError msg)

private def changed (p : Program) (target source : Nat) (f : Func) : Program :=
  let back : Stmt := ⟨.Call none (.Fn source) [] [],0,⟨0,0,0⟩⟩
  let g := {f with body := some [back]}
  {p with fns := p.fns.set target g}

def main (args : List String) : IO Unit := do
  let mut count := 0
  let mut edgesSeen := 0
  let mut controls := 0
  for path in args do
    let bytes := (← IO.FS.readBinFile path).data.toList
    let some p := Subset.readCore bytes | failProbe s!"noncanonical program at {path}"
    let g := graph p
    let some result := traverse g | failProbe s!"cyclic program {p.package}"
    unless check p && layered p && result.clock == p.fns.length do
      failProbe s!"invalid graph order for {p.package}"
    count := count + g.length
    edgesSeen := edgesSeen + g.flatten.length
    for (next,i) in g.zipIdx do
      unless 0 < result.stamp i do failProbe s!"unstamped {p.package} #{i}"
      for j in next do
        let some f := p.fns[j]? | failProbe s!"out-of-range target {p.package} #{j}"
        if j != i then
          unless result.stamp j < result.stamp i do failProbe s!"misordered edge {i} -> {j}"
          if check (changed p j i f) then failProbe s!"accepted cycle at {p.package} #{i} -> #{j}"
          controls := controls + 1
  IO.println s!"Windows function graphs: {args.length} packages, {count} functions, {edgesSeen} edges, {controls} reverse edges rejected"
