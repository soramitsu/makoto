import CoreVCEntryExample
open Makoto.S1.CoreVC.Native
open Entry Entry.Sample

private def carry : Command := .call 0 5 (arg "9")
private def mismatch : Command := .call 2 5 [.Value (.Copy 1)]

def main : IO Unit := do
  let test := Entry.check Example.kernel Example.Verified.preludeBytes
  unless test release && test {release with files := release.files.reverse} do
    throw (IO.userError "rejected release")
  let cases : List (String × List Command) := [
    ("missing return",[carry]),
    ("early return",[.finish,carry,.finish]),
    ("absent copy source",[.copy 1 0,.finish]),
    ("repeat assignment",[carry,carry,.finish]),
    ("wrong width",[carry,.copy 1 0,mismatch,.finish]),
    ("missing argument",[.call 0 5 [],.finish]),
    ("out of range",[.call 0 5 (arg "256"),.finish]),
    ("negative byte",[.call 0 5 (arg "-1"),.finish]),
    ("dangling target",[.call 0 8 (arg "0"),.finish]),
    ("entry as callee",[.call 0 6 [],.finish]),
    ("builtin",[.call 0 1 (arg "0"),.finish]),
    ("unbound destination",[.call 4 5 (arg "1"),.finish])]
  for (label,code) in cases do
    if (scan actual caller code []).isSome then throw (IO.userError ("accepted " ++ label))
  let text := String.ofList (ledger.map fun b => Char.ofNat b.toNat)
  let renamed := (text.replace "main::main" "main::fake").toUTF8.data.toList
  let stale := String.ofList (octs.map fun b => Char.ofNat b.toNat)
  let changed := (stale.replace "\"value\":\"9\"" "\"value\":\"8\"").toUTF8.data.toList
  let some tree := Verify.parse 256 changed | throw (IO.userError "bad mutation")
  let some p := Makoto.S1.Schema.decode tree | throw (IO.userError "malformed mutated program")
  let some f := p.fns[6]? | throw (IO.userError "missing caller")
  let some code := program f | throw (IO.userError "malformed mutated caller")
  unless (scan p f code []).isSome do throw (IO.userError "untyped mutation")
  let changes : List Published.Package := [
    {release with ofuda := renamed}, {release with core := changed},
    {release with files := release.files.tail}, {release with core := octs ++ [32]}]
  for x in changes do
    if test x then throw (IO.userError "accepted stale release")
  IO.println s!"Accepted both orders. Rejected {cases.length} entry changes and {changes.length} package changes."
