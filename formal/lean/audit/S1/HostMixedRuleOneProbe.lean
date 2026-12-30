import HostMixedRuleOne
import Lean.Data.Json

/-! Staged Windows rules-v1 observations. The independent public
    question check never gives the five call-law conclusions to Lean. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
open ServiceRows (Packet)
open ServiceRows.Ukehi (Inventory Label agrees)
open ServiceRows.Discharged
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Ukehi identifiers " ++ msg))

private def readObserved (raw : String) : Except String Inventory := do
  let doc ← Lean.Json.parse raw
  let bs ← (← doc.getObjVal? "bodies").getArr?
  let gs ← (← doc.getObjVal? "goals").getArr?
  let bodies ← bs.toList.mapM fun j => do
    return (← (← j.getObjVal? "id").getNat?,← (← j.getObjVal? "name").getStr?)
  let goals ← gs.toList.mapM fun j => do
    return Label.mk (← (← j.getObjVal? "kind").getStr?) (← (← j.getObjVal? "item").getStr?)
      (← (← j.getObjVal? "id").getStr?) (← (← j.getObjVal? "class").getStr?)
  return ⟨← (← doc.getObjVal? "name").getStr?,← (← doc.getObjVal? "entry").getNat?,
    ← (← doc.getObjVal? "rules").getNat?,bodies,goals⟩

private def controls (p : Schema.Program) (t : Packet) (a : Inventory) : IO Nat := do
  if agrees a {a with rules := 2} || agrees a {a with entry := a.entry+1} ||
      agrees a {a with package := ""} || agrees a {a with goals := a.goals.tail} then
    bad "header or missing claim"
  for (_,n) in a.bodies.zipIdx do
    if agrees a {a with bodies := a.bodies.eraseIdx n} then bad "missing body"
  let mut swaps := 0
  for (g,n) in a.goals.zipIdx do
    for changed in [{g with id := g.id ++ "0"},{g with cls := "other"},
        {g with item := ""},{g with kind := "unknown"}] do
      if agrees a {a with goals := a.goals.set n changed} then bad g.id
    if let some next := a.goals[n+1]? then
      if g.item != next.item then
        let other := (a.goals.set n next).set (n+1) g
        if agrees a {a with goals := other} then bad "interchanged items"
        swaps := swaps+1
  for (l,n) in p.lemmas.zipIdx do
    if ServiceRows.Discharged.plain {p with lemmas := p.lemmas.set n {l with body := none}} then bad "absent lemma body"
    if ServiceRows.same t {t with lemmas := t.lemmas.eraseIdx n} then bad "dropped declaration"
  for ((i,gs),n) in t.functions.zipIdx do
    for (g,j) in gs.zipIdx do
      if ServiceRows.Discharged.internal g then
        let edit := {g with claim := g.claim.not}
        if ServiceRows.same t {t with functions := t.functions.set n (i,gs.set j edit)} ||
            ServiceRows.same t {t with functions := t.functions.set n (i,gs.eraseIdx j)} then
          bad "changed or omitted local call law"
  return swaps

def main (paths : List String) : IO Unit := do
  let mut swaps := 0
  let mut empty := 0
  let mut publishedQuestions := 0
  let mut laws := 0
  let mut bodies := 0
  let cases := [("codec",52,1),("divrem",42,0),("fill",54,0),("ledger",77,2),
    ("mask",11,2),("octet",11,0),("pair",20,0),("search",53,0),("transfer",28,0),
    ("workspace",80,0)]
  for (pack,goals,expectedLaws) in cases do
    let [file] := paths.filter (·.endsWith (pack ++ ".json")) | bad pack
    let bs := (← IO.FS.readBinFile file).data.toList
    let raw ← IO.FS.readFile ((System.FilePath.mk file).withExtension "ukehi")
    let observed ← IO.ofExcept (readObserved raw)
    let some (p,t) := ServiceRows.Discharged.observe bs observed | bad (pack ++ " mismatch")
    unless p.package == pack && observed.goals.length == goals &&
        (published t).length == goals && (extra t).length == expectedLaws do bad pack
    swaps := swaps + (← controls p t observed)
    empty := empty + t.functions.countP (fun r => r.2.isEmpty)
    laws := laws + (extra t).length
    publishedQuestions := publishedQuestions + observed.goals.length
    bodies := bodies + observed.bodies.length
  unless swaps == 84 && empty == 2 && publishedQuestions == 428 && laws == 5 &&
    bodies == 42 && !ServiceRows.Discharged.eligible .heap do bad "coverage totals"
  IO.println "Rules v1 matched 428 ordered identifiers in 42 bodies and declarations. Kept 5 additional call laws. Refused missing bodies, altered labels, 84 cross-item swaps and changes to lemma declarations or call laws."
