import HostTypedMain

/-! Exercise the entry check on each canonical Core. Mutate the decoded
    program in memory after checking the original bytes. An equally shaped
    second function cannot stand in for the actual entry. -/
open Makoto.S1 Schema Cooperative Network
open Typed.Clock.Package (mainCheck)
set_option autoImplicit false
set_option maxRecDepth 65536

private def fail {α : Type} (msg : String) : IO α := throw (IO.userError msg)

private def exercise (root : System.FilePath) (name : String) : IO Bool := do
  let file := root / s!"{name}.json"
  let some p := Raw.decodeAll (← IO.FS.readBinFile file).data.toList | fail s!"{name}: decode"
  let some fid := p.entry | fail s!"{name}: entry"
  let some f := p.fns[fid]? | fail s!"{name}: function"
  unless p.package == name && mainCheck p fid do fail s!"{name}: main check"
  unless f.mayDiverge == (name == "gate" || name == "echo") do fail s!"{name}: mode"
  let other := p.fns.length
  let extended := {p with fns := p.fns ++ [f]}
  unless mainCheck {extended with entry := some other} other do fail s!"{name}: changed entry"
  if mainCheck extended other then fail s!"{name}: accepted a different function"
  if mainCheck {p with entry := none} fid then fail s!"{name}: absent entry"
  if mainCheck {p with entry := some other} other then fail s!"{name}: missing function"
  let clause : Clause := ⟨⟨.Bool true,.Bool,f.span⟩,.Inline,f.span⟩
  for g in [{f with body := none},{f with params := [⟨0,.Value⟩]},
      {f with requires := [clause]}] do
    if mainCheck {p with fns := p.fns.set fid g} fid then fail s!"{name}: altered signature"
  return !f.mayDiverge

def main (args : List String) : IO Unit := do
  let root::_ := args | fail "provide Windows Core directory"
  let packages := ["codec","crypto","divrem","echo","files","fill","gate","ledger",
    "mask","octet","pair","search","tls","transfer","workspace"]
  let mut total := 0
  for name in packages do
    if ← exercise (System.FilePath.mk root) name then total := total + 1
  unless total == 13 do fail "unexpected count of total entries"
  IO.println s!"Checked {packages.length} decoded main signatures, {total} marked total."
  IO.println "Accepted changed entry indices with matching functions, refused six edits per package."
