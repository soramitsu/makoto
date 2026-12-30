import ValidatorBridgeJoinHostSlots

/-! Compare the selected entry set at every pruning step. The
    candidate search supplies only indices, and the byte check
    discharges the actual closed-call condition independently. -/
open Makoto.S1 Raw Raw.Full HostLive
open ValidatorBridge.Flow.Joins.Interprocedural
set_option autoImplicit false

private def valid (p : Schema.Program) (slots : List Nat) (i : Nat) : Bool :=
  p.fns[i]?.any fun f => StaticFlow.accepts p f slots.contains

private def choose (p : Schema.Program) (fuel : Nat) : Nat → List Nat → IO (List Nat)
  | 0,_ => throw (IO.userError "unstable selection")
  | n+1,slots => do
    let next := slots.filter (passes p slots fuel)
    unless next == slots.filter (valid p slots) do throw (IO.userError "changed host support")
    if next == slots then return next
    choose p fuel n next

private def failed {α : Type} (why : String) : IO α := throw (IO.userError why)

def main (paths : List String) : IO Unit := do
  let mut covered := 0
  let mut total := 0
  let mut whole := 0
  let mut mandatory := 0
  for path in paths do
    let some name := (System.FilePath.mk path).fileStem | failed "missing name"
    let bs := (← IO.FS.readBinFile path).data.toList
    let some p := Goal.Subset.readCore bs | failed s!"invalid source {path}"
    let ids := (p.fns.zipIdx.filter fun (f,_) => f.body.isSome).map Prod.snd
    let slots ← choose p 256 (ids.length+1) ids
    let ordinary := Ordinary.all p 256
    unless ordinary == Calls.accepts Ordinary.rule p do failed "changed ordinary support"
    let choice := if ordinary then Scope.ordinary else Scope.host slots
    let listed := entries p choice
    let full := listed == ids
    let some actual := verify bs 256 choice full | failed "invalid choice"
    unless actual.package == name && entries actual choice == listed do failed "changed identity"
    if checked p 0 choice || selection p (p.fns.length::slots) 256 || selection p slots 0 ||
        selection p [] 256 || selection p (slots ++ slots) 256 || selection p (0::slots) 256 then
      failed "unchecked entries"
    let mut required := []
    if !ordinary then
      for j in slots do
        let rest := slots.erase j
        let valid := selection p rest 256
        unless valid == StaticFlow.selection p rest do failed "changed closure"
        if !valid then required := required ++ [j]
      mandatory := mandatory + required.length
    if name == "gate" || name == "mask" then
      for bad in [bs.dropLast,bs ++ [32]] do
        if (verify bad 256 choice false).isSome then failed "changed bytes"
    if !full then
      if (verify bs 256 choice true).isSome then failed "incomplete selection counted as whole"
      unless name == "echo" && ids.filter (fun i => !listed.contains i) == [7,10,14] do
        failed "unexpected omissions"
      for j in [7,10,14] do
        if selection p (j::slots) 256 then failed "unchecked Echo entry"
    else whole := whole + 1
    let route := if ordinary then "ordinary" else "host"
    IO.println s!"{name} {route} {listed.length}/{ids.length} slots {listed} required host callees {required}"
    covered := covered + listed.length
    total := total + ids.length
  IO.println s!"All bodies in {whole}/{paths.length} packages. Checked {covered}/{total} entries. Rejected {mandatory} host callee omissions."
