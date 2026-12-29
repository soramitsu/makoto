import EchoAllocationSwitch

/-! Both allocation choices, the two switch sites and the rollback arm
    of the released service, with a sentinel outside the window. -/
open Makoto.S1 EchoShared EchoShared.Allocation
set_option autoImplicit false
set_option maxRecDepth 8192

private def failCase {α : Type} (msg : String) : IO α := throw (IO.userError msg)

private def ambient : LocalFrame := fun
  | 5 => some (.num .i64 42)
  | _ => none

private def controls (p : Schema.Program) : IO Nat := do
  let some f := p.fns[10]? | failCase "missing entry"
  let some code := f.body | failCase "missing body"
  let mut edits := 0
  for index in ([11,15] : List Nat) do
    let some ⟨.Switch (.Move src)
        [⟨.Bind 1 [some k],[⟨.Let dst (.Use (.Move y)),site,span⟩]⟩,⟨.None,no⟩],num,sp⟩ :=
        code[index]? | failCase "unexpected switch"
    let make := fun op pat rhs denied => Schema.Stmt.mk
      (.Switch op [⟨pat,[⟨.Let dst (.Use rhs),site,span⟩]⟩,⟨.None,denied⟩]) num sp
    let old := Schema.Pattern.Bind 1 [some k]
    let edit := fun stmt => check {p with fns := p.fns.set 10 {f with body := some (code.set index stmt)}}
    for bad in [make (.Copy src) old (.Move y) no,
        make (.Move src) (.Bind 0 [some k]) (.Move y) no,
        make (.Move src) (.Bind 1 [some dst]) (.Move y) no,
        make (.Move src) old (.Copy y) no,
        make (.Move src) old (.Move y) (no.drop 1)] do
      if edit bad then failCase "altered binder or omitted denial step"
      edits := edits + 1
  return edits

def main (paths : List String) : IO Unit := do
  let [path] := paths | failCase "expected echo.json"
  let bytes := (← IO.FS.readBinFile path).data.toList
  let some p := EchoLock.decode bytes | failCase "decode"
  unless p.package == "echo" && check p do failCase "unrecognized setup"
  let edits ← controls p
  let input := setSlot ambient 7 (some zeroStats)
  let m := mutexHandle 13
  let a := counter 27 2
  for first in [false,true] do
    for second in [false,true] do
      let o := fun i => if i == 41 then first else second
      let some (k,status,t) := replay o 41 input m a | failCase "failed setup"
      let installed := first && second
      unless k == 42 + first.toNat && status == (if installed then none else some 2) do
        failCase "unexpected result or allocation count"
      let expected := if installed then install ambient m a else ambient
      unless (List.range 50).all (fun i => samePayload (t i) (expected i)) do
        failCase "temporary, stale handle or damaged ambient slot"
  for i in [8:18] do
    if (replay (fun _ => true) 41 (setSlot input i (some .unit)) m a).isSome then
      failCase "overwritten live local"
  if (replay (fun _ => true) 41 ambient m a).isSome then failCase "missing Stats"
  IO.println s!"Echo allocation 4 reply combinations, {edits} code and 11 frame rejections"
