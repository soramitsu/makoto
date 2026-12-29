import HostFill

/-! Check all recipes on the original decoded Core. The control substitutions
    use proved claims too, so rejection requires checking their actual use. -/
open Makoto.S1 Raw Full Goal ArrayRecipe
set_option autoImplicit false

private def different : Recipe :=
  ⟨[], .prop true, by intros; simp⟩

private def additional (r : Recipe) : Recipe :=
  ⟨.prop false :: r.hyps, r.claim,
   by intro _ p ρ h; exact r.proof p ρ fun a mem => h a (.tail _ mem)⟩

private def failCheck {α : Type} (why : String) : IO α :=
  throw (IO.userError ("fill " ++ why))

def main (args : List String) : IO Unit := do
  let [path] := args | failCheck "expected core.json"
  let bs := (← IO.FS.readBinFile path).data.toList
  let some p := ArrayRecipe.verify bs Fill.rows | failCheck "verification"
  unless p.fns.length == 10 && Fill.rows.map List.length == [0,0,0,0,0,6,3,5,5,23] do
    failCheck "shape"
  unless (ArrayRecipe.verify (bs ++ [32]) Fill.rows).isNone do failCheck "trailing byte"
  let some worker := Fill.rows[9]? | failCheck "worker"
  let some row := worker[14]? | failCheck "preservation"
  for (name,changed) in [
      ("missing body",Fill.rows.take 9),
      ("missing goal",Fill.rows.set 9 (worker.take 22)),
      ("changed order",Fill.rows.set 9 worker.reverse),
      ("other claim",Fill.rows.set 9 (worker.set 14 different)),
      ("extra premise",Fill.rows.set 9 (worker.set 14 (additional row)))] do
    unless !Goal.Package.table replay p changed do failCheck name
  IO.println "fill functions=10 bodies=5 rows=42 controls=6"
