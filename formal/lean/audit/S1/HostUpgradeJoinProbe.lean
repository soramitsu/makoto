import HostUpgradeJoin
import HostReadyInputs

/-! Run the six real credential edges on synthetic output roots. Check the
    constant input view, the suspended output holes and the child types. -/
open Makoto.S1 Schema Raw Full HostLive HostLive.Samples StaticFlow
set_option autoImplicit false
set_option maxRecDepth 8192

private def checkSite (p : Schema.Program) (g : Func) (code : Block) (site key root : Nat) : IO Unit := do
  let some x := code.find? (·.site == site) | failCase "missing credential call"
  let .Call (some _) (.Fn j) xs [] := x.kind | failCase "call shape"
  let [.Const k,.Mut ⟨d,[]⟩] := xs | failCase "argument shape"
  unless j == 6 && key == k && root == d && Sequence.byCredential 6 j xs do failCase "wrong edge"
  let some arg := Constant.bytes p k | failCase "literal key"
  let out := Calls.scratchBytes 4096
  let s : Store := {locals := List.replicate d empty ++ [out]}
  let some (vs,looks,back,t) := Calls.lend p (Calls.elems p g) s 0 g.params xs | failCase "lending"
  let [(0,none)] := looks | failCase "constant lost"
  let [(1,some ⟨slot,[]⟩)] := back | failCase "return target"
  let some (.node .array holes) := t.locals[d]? | failCase "suspended root"
  unless slot == d && holes == List.replicate 4096 empty && vs == [Constant.value arg,out] &&
      Full.typed p g (Goal.loaded g vs) do failCase "child frame"
  if Sequence.byCredential 5 j xs || Sequence.byCredential 6 j [.Const k,.Shared ⟨d,[]⟩] ||
      Sequence.byCredential 6 j [.Const k,.Mut ⟨d,[.Range 0 1]⟩] ||
      (Calls.lend p (Calls.elems p g) t 0 g.params xs).isSome then failCase "altered loan"

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected TLS"
  let p ← program path
  let some g := p.fns[6]? | failCase "credential"
  unless Credential.declared g do failCase "credential signature"
  for (i,s,b) in [(7,13,9),(8,23,13)] do
    let some f := p.fns[i]? | failCase "caller"
    let some code := f.body | failCase "caller body"
    unless Sequence.chain p (Sequence.byCredential 6) code && !Sequence.chain p Sequence.closed code do
      failCase s!"credential policy in {i}"
    for n in [:3] do checkSite p g code (s + 2*n) (n+1) (b+n)
  IO.println "TLS 6 credential calls, 6 typed child frames, 24 edge and loan controls"
