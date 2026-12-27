import EchoTestEntries

/-! The checked nullary callers, with and without input, run on the
    original decoded call machine. Keep argument rejection distinct
    from the machine's depth and step limits. -/
open Makoto.S1 Schema Raw Full Goal EchoTestEntries
set_option autoImplicit false
set_option maxRecDepth 8192

private def issue {α : Type} (s : String) : IO α := throw (IO.userError s)

private def edits (f : Func) : List Func :=
  let clause : Clause := ⟨⟨.Bool true,.Bool,f.span⟩,.Inline,f.span⟩
  [{f with name := {f.name with modName := "other"}},
   {f with name := {f.name with name := ""}},
   {f with isPublic := true}, {f with inlineAlways := true}, {f with clearRegisters := true},
   {f with contractCases := ["other"]}, {f with traitContract := some ⟨[],[]⟩},
   {f with decreases := [clause.prop]}, {f with intrinsic := some .ReadByte},
   {f with effects := [.Io]}, {f with ensures := [clause]}, {f with body := none},
   {f with test := false}, {f with params := [⟨0,.Value⟩]},
   {f with params := [⟨0,.Ghost⟩]}, {f with requires := [clause]},
   {f with ret := .Bool}, {f with mayDiverge := true}]

private def exercise (p : Program) (i : Nat) : IO Unit := do
  let some f := p.fns[i]? | issue "missing caller"
  let variants := edits f
  unless variants.length == 18 do issue "declaration controls"
  for g in variants do
    if declarations {p with fns := p.fns.set i g} then issue "changed test declaration"
  let streams : List Calls.Oracle := [Calls.noInput,fun j => some (UInt8.ofNat (j+13))]
  for stream in streams do
    let .success out := Calls.enter p i [] ⟨65536,2⟩ 131072 stream | issue "caller did not return"
    unless out.value == Full.unit do issue "test returned a non-unit value"
  for args in [[Full.unit],[number 7 .U8,bit false]] do
    let .rejected .invalid 0 0 := Calls.enter p i args ⟨65536,2⟩ 131072 |
      issue "accepted nonempty arguments"
  for budget in [(⟨16,0⟩ : Budget),⟨0,2⟩,⟨65536,1⟩] do
    let .rejected .limit _ _ := Calls.enter p i [] budget 131072 | issue "wrong execution limit"

def main (args : List String) : IO Unit := do
  let [path] := args | issue "expected echo.json"
  let bs := (← IO.FS.readBinFile path).data.toList
  unless EchoTestEntries.verify bs do issue "original caller verification failed"
  let some p := Subset.readCore bs | issue "noncanonical Core"
  unless callers == [11,12,19] do issue "unexpected caller inventory"
  for i in callers do exercise p i
  if declarations {p with package := "other"} then issue "accepted a different package"
  IO.println "Echo tests 11, 12 and 19 returned Unit in 6 runs and hit 9 budget limits."
  IO.println "Rejected 54 declaration edits, 1 package edit and 6 nonempty argument lists."
