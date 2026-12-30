import HostTypedIndexCases

/-! Count checked direct reads and refuse missing supporting clauses,
    unguarded branches and one-past-the-end or negative array indices. -/
open Makoto.S1 Raw.Full Raw.Full.Goal
open WindowsMeaning.Specifications.Bounds
set_option autoImplicit false
set_option maxRecDepth 65536

private def fail {α : Type} (why : String) : IO α :=
  throw (IO.userError ("index paths " ++ why))

private def casesOf : List String :=
  ["codec","crypto","divrem","echo","files","fill","gate","ledger","mask","octet",
    "pair","search","tls","transfer","workspace"]

mutual
private def reads : Schema.Spec → Nat
  | ⟨.SeqIndex a b,_,_⟩ => 1 + reads a + reads b
  | ⟨.Old a,_,_⟩ | ⟨.Lift a,_,_⟩ => reads a
  | ⟨.Binary _ a b,_,_⟩ | ⟨.Machine _ _ [a,b],_,_⟩ => reads a + reads b
  | ⟨.Call _ xs,_,_⟩ => argReads xs
  | ⟨.Forall [⟨_,_,_,some (a,b)⟩] c,_,_⟩ => reads a + reads b + reads c
  | ⟨.Match _ [⟨_,a⟩,⟨_,b⟩],_,_⟩ => reads a + reads b
  | _ => 0
private def argReads : List Schema.Spec → Nat
  | [] => 0
  | a::xs => reads a + argReads xs
end

private def edits (p : Schema.Program) (r : WindowsMeaning.Table) : IO Unit := do
  let name := p.package
  for (key,i) in [("pair",5),("fill",9),("workspace",6),("ledger",8),("echo",6)] do
    if name == key then
      let some f := p.fns[i]? | fail "target"
      if body p r {f with requires := f.requires.drop 1} then fail ("missing precondition " ++ key)
  if name == "echo" then
    let some f := p.fns[20]? | fail "frame"
    if body p r {f with ensures := f.ensures.drop 1} then fail "sentinel"
  if name == "crypto" || name == "workspace" then
    let i := if name == "crypto" then 7 else 6
    let j := if name == "crypto" then 3 else 10
    let some f := p.fns[i]? | fail "guard"
    let some c := f.ensures[j]? | fail "guard clause"
    let .Binary .Implies _ rhs := c.prop.kind | fail "implication"
    if body p r {f with ensures := f.ensures.set j {c with prop := rhs}} then fail "unguarded read"
  if name == "search" then
    let some f := p.fns[10]? | fail "search"
    let [c] := f.ensures | fail "search clause"
    let .Match v [⟨pat,a⟩,other] := c.prop.kind | fail "match"
    let .Binary .And _ rhs := a.kind | fail "conjunction"
    let changed := {c.prop with kind := .Match v [⟨pat,rhs⟩,other]}
    if body p r {f with ensures := [{c with prop := changed}]} then fail "unchecked Some"
  if name == "codec" then
    let some f := p.fns[8]? | fail "codec"
    let some c := f.ensures[0]? | fail "array clause"
    let .Binary .Eq ⟨.Lift a,_,_⟩ _ := c.prop.kind | fail "array equality"
    let .SeqIndex xs idx := a.kind | fail "array read"
    let checkAt := fun s =>
      inspect p r f true (exitFacts p r f) 64 emptyNames []
        {a with kind := .SeqIndex xs {idx with kind := .Int s}}
    unless checkAt "0" && checkAt "1" do fail "valid elements"
    for s in ["-1","2","18446744073709551615","no"] do
      if checkAt s then fail "out-of-range read"
    if inspect p r f true (exitFacts p r f) 0 emptyNames [] a then fail "exhaustion"

def main (args : List String) : IO Unit := do
  let [inputs] := args | fail "inputs"
  let mut bodies := 0
  let mut entries := 0
  let mut exits := 0
  for name in casesOf do
    let bs := (← IO.FS.readBinFile (System.FilePath.mk inputs / (name ++ ".json"))).data.toList
    let ids := if name == "echo" then [10] else []
    let some (p,r) := WindowsMeaning.Specifications.Bounds.check bs ids | fail name
    unless p.package == name do fail "package"
    for f in p.fns do
      if f.body.isSome then
        bodies := bodies + 1
        entries := entries + argReads (f.requires.map (·.prop))
        exits := exits + argReads (f.ensures.map (·.prop))
    edits p r
    IO.println s!"{name} checked guarded reads"
    (← IO.getStdout).flush
  unless bodies == 74 && entries == 2 && exits == 61 do fail s!"coverage {bodies} {entries} {exits}"
  IO.println "Checked 74 bodies with 2 entry and 61 return reads. Rejected 14 invalid paths."
