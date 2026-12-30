import HostTypedStrictNestedScan

/-! Check every nested call, including guarded recursive arms.
    Mutate arity, argument source and return annotation independently. -/
open Makoto.S1 Raw.Full Raw.Full.Goal
open WindowsMeaning.Specifications.Demands.Typed.Strict.Nested
set_option autoImplicit false
set_option maxRecDepth 65536

private def fail {α : Type} (why : String) : IO α :=
  throw (IO.userError ("nested calls " ++ why))

private def casesOf : List String :=
  ["codec","crypto","divrem","echo","files","fill","gate","ledger","mask","octet",
    "pair","search","tls","transfer","workspace"]

def main (args : List String) : IO Unit := do
  let [inputs] := args | fail "inputs"
  let mut count : Nat × Nat := (0,0)
  for name in casesOf do
    let bs := (← IO.FS.readBinFile (System.FilePath.mk inputs / (name ++ ".json"))).data.toList
    let ids := if name == "echo" then [10] else []
    let some (p,r) := WindowsMeaning.Specifications.Demands.Typed.Strict.Nested.check bs ids | fail name
    unless p.package == name do fail "package"
    for (g,i) in p.specFns.zipIdx do
      let some labels := inventory g.body | fail "unsupported body"
      for s in labels do
        let some first := s.args[0]? | fail "missing argument"
        if accepted p r i g {s with ty := .Unit} ||
            accepted p r i g {s with args := []} ||
            accepted p r i g {s with id := 117} then fail "changed call"
        if s.id == i then
          if accepted p r i {g with recursive := false} s then fail "recursive flag"
          count := (count.1 + 1,count.2)
        else
          let wrong := {first with kind := .Local 117}
          if accepted p r i g {s with args := s.args.set 0 wrong} ||
              accepted p r 0 {g with recursive := false} s then fail "invalid dependency"
          count := (count.1,count.2 + 1)
    IO.println s!"{name} checked nested argument and result carriers"
    (← IO.getStdout).flush
  unless count == (3,5) do fail s!"coverage {count.1} {count.2}"
  IO.println "Checked 3 recursive and 5 cross-declaration calls. Rejected 37 call edits."
