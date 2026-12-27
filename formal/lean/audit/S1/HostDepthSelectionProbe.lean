import HostFlowSelection
import HostReadyInputs
import HostDepthScan

/-! Measure the least structural frame budget for every selected body.
    The scan checks all syntactic branches, including paths that a
    particular invocation may never take. Its first argument after
    the program is traversal fuel. The running frame costs one more
    than the additional frames checked by the scan. -/
open Makoto.S1 Schema Raw HostLive HostLive.Samples
set_option autoImplicit false

private def measured (p : Schema.Program) (code : Block) :
    Option {d : Nat // Ceiling.scan p 96 d code = true ∧
      ∀ j, j < d → Ceiling.scan p 96 j code = false} :=
  match found : (List.range 96).find? (fun d => Ceiling.scan p 96 d code) with
  | none => none
  | some d => some ⟨d,by
    obtain ⟨ok,_,smaller⟩ := List.find?_range_eq_some.mp found
    exact ⟨ok,fun j less => by simpa using smaller j less⟩⟩

/-- Gate's main and draw both take no arguments and return U8. A
    direct self-call keeps the local call check valid, but requires
    an unbounded number of additional frames. -/
private def recursiveGate (p : Schema.Program) (slots : List Nat) : IO Unit := do
  let some f := p.fns[6]? | failCase "missing Gate main"
  let some (⟨.Call (some 0) (.Fn 5) [] [],0,sp⟩::tail) := f.body | failCase "changed Gate entry"
  let code : Block := ⟨.Call (some 0) (.Fn 6) [] [],0,sp⟩::tail
  let q := {p with fns := p.fns.set 6 {f with body := some code}}
  unless StaticFlow.selection q slots do failCase "recursive call no longer checks locally"
  if (measured q code).isSome || Ceiling.scan q 96 96 code then
    failCase "finite structural depth for recursive Gate entry"

private def inspect (path name : String) (count : Nat) (expected : List (Nat × Nat)) :
    IO (List Nat) := do
  let p ← program path
  unless p.package == name do failCase s!"expected {name}"
  let ids := p.fns.zipIdx.filterMap fun (f,i) => if f.body.isSome then some i else none
  let slots := expected.map Prod.fst
  unless ids == List.range' 5 count && StaticFlow.selection p slots do
    failCase s!"unexpected bodies or unclosed selection in {name}"
  -- Compare the pinned set to all candidates, including excluded
  -- functions, using the permissive set of all actual body indices.
  let candidates := ids.filter fun i => p.fns[i]?.any fun f => StaticFlow.accepts p f ids.contains
  unless candidates == slots do failCase s!"changed structural selection for {name}"
  let mut depths := []
  for (i,frames) in expected do
    let some f := p.fns[i]? | failCase "missing selected slot"
    let some code := f.body | failCase "missing body"
    let label := s!"{name} {i} {f.name.modName}::{f.name.name}"
    let some ⟨d,_⟩ := measured p code | failCase s!"no depth for {label}"
    unless 1 + d == frames && Ceiling.scan p 96 (frames-1) code do failCase s!"depth changed {label}"
    if frames > 1 && Ceiling.scan p 96 (frames-2) code then failCase s!"underestimate {label}"
    IO.println s!"{label} depth {frames}"
    depths := (1+d)::depths
  if name == "gate" then recursiveGate p slots
  return depths

def main (paths : List String) : IO Unit := do
  let [gate,files,echo,tls,crypto] := paths | failCase "expected Gate, Files, Echo, TLS and Crypto"
  let a ← inspect gate "gate" 4 [(5,2),(6,3),(7,1),(8,1)]
  let b ← inspect files "files" 3 [(5,1),(6,2),(7,3)]
  let c ← inspect echo "echo" 16 [(5,1),(6,1),(8,2),(9,2),(11,2),(12,2),(13,2),
    (15,1),(16,1),(17,1),(18,2),(19,2),(20,1)]
  let d ← inspect tls "tls" 5 [(5,1),(6,2),(7,3),(8,3),(9,4)]
  let e ← inspect crypto "crypto" 4 [(5,3),(6,2),(7,1),(8,4)]
  let all := a ++ b ++ c ++ d ++ e
  let counts := [1,2,3,4].map fun depth => all.count depth
  let lower := (all.filter (· > 1)).length
  unless all.length == 29 && counts == [11,11,5,2] && lower == 18 do failCase "depth coverage"
  IO.println s!"depths 1..4 {counts}, {all.length} bodies, {lower} one-less rejections, 1 recursive rejection"
