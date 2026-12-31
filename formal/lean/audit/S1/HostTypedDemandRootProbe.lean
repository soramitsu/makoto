import HostTypedDemandRoots

/-! Read every direct recursive application at its original position
    in an executable contract. Reject altered vectors and borrowers. -/
open Makoto.S1 Raw.Full Raw.Full.Goal
open WindowsMeaning.Specifications.Demands.Typed.Roots
set_option autoImplicit false
set_option maxRecDepth 65536

private def fail {α : Type} (why : String) : IO α :=
  throw (IO.userError ("recursive sites " ++ why))

private def casesOf : List String :=
  ["codec","crypto","divrem","echo","files","fill","gate","ledger","mask","octet",
    "pair","search","tls","transfer","workspace"]

def main (args : List String) : IO Unit := do
  let [inputs] := args | fail "inputs"
  let mut counts : Nat × Nat := (0,0)
  for name in casesOf do
    let bs := (← IO.FS.readBinFile (System.FilePath.mk inputs / (name ++ ".json"))).data.toList
    let ids := if name == "echo" then [10] else []
    let some (p,_) := WindowsMeaning.Specifications.Demands.Typed.Roots.check bs ids | fail name
    unless p.package == name do fail "package"
    let prior := counts.2
    for f in p.fns do
      if f.body.isSome then
        for c in f.requires ++ f.ensures do
          let some refs := listed c.prop | fail "unsupported expression"
          counts := (counts.1 + refs.length,counts.2)
          for site in refs do
            let i := site.1
            let es := site.2
            let some callee := p.specFns[i]? | fail "unknown declaration"
            if callee.recursive then
              counts := (counts.1,counts.2 + 1)
              let some first := es[0]? | fail "first argument"
              let some decl := f.locals[0]? | fail "missing slice"
              let unknown := {first with kind := .Local 97}
              let wrong := {f with locals := f.locals.set 0 {decl with ty := .Bool}}
              if fetch p f (i,[]) || fetch p f (i,es.set 0 unknown) || fetch p wrong (i,es) then
                fail "altered arguments"
    let expected := if name == "ledger" then 2 else if name == "workspace" || name == "echo" then 1 else 0
    unless counts.2 - prior == expected do fail ("recursive occurrence count " ++ name)
    IO.println s!"{name} checked first recursive sites"
    (← IO.getStdout).flush
  unless counts.1 == 18 && counts.2 == 4 do fail s!"coverage {counts.1} {counts.2}"
  IO.println "Checked 18 contract calls including 4 recursive entries. Rejected 12 altered argument lists or borrowers."
