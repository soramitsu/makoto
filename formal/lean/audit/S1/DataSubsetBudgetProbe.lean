import DataSubsetOctet

/-! The untrusted split retains the transitive callees of each entry.
    Negative cases include omitting a callee from just one part and
    changing the certificate inventory without changing the program. -/
open Makoto.S1 Schema Raw Full Goal
set_option autoImplicit false
set_option maxRecDepth 65536

private def fail {α : Type} (msg : String) : IO α := throw (IO.userError msg)

private def load (path : String) : IO (List UInt8 × Program) := do
  let bytes := (← IO.FS.readBinFile path).data.toList
  let some p := Subset.readCore bytes | fail "core"
  return (bytes,p)

private def before (p : Program) (i : Nat) (vs : List Full.Value)
    (b : Budget) (fuel : Nat) (input : Calls.Oracle) := Calls.enter p i vs b fuel input

private def compare (p q : Program) (i : Nat) (args : List Full.Value)
    (input : Calls.Oracle) : IO (Nat × Nat) := do
  let mut stopped := 0
  let mut returned := 0
  for steps in [0,1,3,8,16,64] do
    for depth in [0,1,2,5] do
      for fuel in [0,1,5,17,256] do
        let b : Budget := ⟨steps,depth⟩
        match before q i args b fuel input, before p i args b fuel input with
        | .rejected .limit s t, .rejected .limit a b =>
          unless s == a && t == b do fail "changed cutoff"
          stopped := stopped+1
        | .success u,.success v =>
          unless u.value == v.value && u.state.ticks == v.state.ticks &&
              u.history.length == v.history.length do fail "changed return"
          returned := returned+1
        | _,_ => fail s!"unexpected response at {p.package} {i} steps={steps} depth={depth} fuel={fuel}"
  unless stopped > 0 && returned > 0 do fail "missing outcomes"
  return (stopped,returned)

def main (args : List String) : IO Unit := do
  let [octet,gate,codec] := args | fail "expected octet, gate, codec"
  let (wire,p) ← load octet
  unless wire == Cert.Octet.core do fail "different reviewed octet"
  let parts := [[5],[5,6]]
  let replay := Package.Guarded.replay Cert.Steps.checker
  let rows := Cert.Octet.rows
  unless (Subset.verifyRowsAt replay 256 wire parts rows).isSome do fail "octet proof"
  for edit in [rows.drop 1, rows ++ [[]], rows.set 5 [], rows.set 6 [none,none],
      rows.set 5 [some Cert.Octet.second,some Cert.Octet.first]] do
    if Package.table replay p edit then fail "malformed rows"
  for bad in [[],[[5]],[[5],[6]],[[],[5,6]],[[5,6],[7]],[[5,6],[p.fns.length]]] do
    if Subset.cover p bad then fail "incomplete or invalid cover"
  let (_,r) ← load codec
  let groups := [[5,8,9,10],[6,8,9,10],[7,8,9,10]]
  unless Subset.cover r groups do fail "codec cover"
  if Subset.cover r [[5,8,9,10],[6,8,10],[7,8,9,10]] then fail "hidden helper"
  let (_,g) ← load gate
  let some f := g.fns[8]? | fail "missing helper"
  let partialGate := {g with fns := g.fns.set 8 {f with mayDiverge := true}}
  unless Subset.check partialGate [8].contains &&
      Subset.allRows partialGate [8] Subset.Scalar.accepts do fail "rejected mayDiverge helper"
  if Subset.eligible partialGate 8 then fail "termination claimed for mayDiverge"
  let mut counts := []
  for n in [0,1,255] do
    let view := Subset.program partialGate [8].contains
    counts := (← compare partialGate view 8 [number n .U8] Calls.noInput)::counts
  for input in [none,some 0,some 254,some 255] do
    counts := (← compare p (Subset.program p [5,6].contains) 6 [] (fun _ => input))::counts
  counts := (← compare r (Subset.program r [6,8,9,10].contains) 6 [] Calls.noInput)::counts
  let stopped := counts.foldl (fun a b => a+b.1) 0
  let returned := counts.foldl (fun a b => a+b.2) 0
  IO.println s!"Windows body covers: {stopped} exact limits, {returned} returns, 7 cover edits, 5 row edits, 1 mayDiverge control"
