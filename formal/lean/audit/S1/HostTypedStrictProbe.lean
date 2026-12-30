import HostTypedStrictCalls

/-! Check every annotated call, including repeats in different arms.
    Mutate arity, argument source and return annotation independently. -/
open Makoto.S1 Raw.Full Raw.Full.Goal
open WindowsMeaning.Specifications.Demands.Typed.Strict
set_option autoImplicit false
set_option maxRecDepth 65536

private def fail {α : Type} (why : String) : IO α :=
  throw (IO.userError ("strict contract calls " ++ why))

private def casesOf : List String :=
  ["codec","crypto","divrem","echo","files","fill","gate","ledger","mask","octet",
    "pair","search","tls","transfer","workspace"]

def main (args : List String) : IO Unit := do
  let [inputs] := args | fail "inputs"
  let mut count : Nat × Nat := (0,0)
  for name in casesOf do
    let bs := (← IO.FS.readBinFile (System.FilePath.mk inputs / (name ++ ".json"))).data.toList
    let ids := if name == "echo" then [10] else []
    let some (p,r) := WindowsMeaning.Specifications.Demands.Typed.Strict.check bs ids | fail name
    unless p.package == name do fail "package"
    for f in p.fns do
      if f.body.isSome then
        for c in f.requires ++ f.ensures do
          let some labels := inventory c.prop | fail "unsupported expression"
          for s in labels do
            let some first := s.args[0]? | fail "missing vector"
            let some decl := p.specFns[s.id]? | fail "missing declaration"
            let wrong := {first with kind := .Local 117}
            if accepted p r f {s with ty := .Unit} ||
                accepted p r f {s with args := []} ||
                accepted p r f {s with args := s.args.set 0 wrong} then fail "changed call"
            let guardCount := if WindowsMeaning.Specifications.Demands.route decl == some .divisor
              then 1 else 0
            count := (count.1 + 1,count.2 + guardCount)
    IO.println s!"{name} checked strict argument and result carriers"
    (← IO.getStdout).flush
  unless count.1 == 18 && count.2 == 2 do fail s!"coverage {count.1} {count.2}"
  IO.println "Checked 18 strict call signatures and results including 2 division guards. Rejected 54 call edits."
