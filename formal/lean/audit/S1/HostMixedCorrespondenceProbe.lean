import HostMixedCorrespondence
import Lean.Data.Json

/-! Compare the Rust observer's actual .ukehi record, including the
    three zero-question bodies. The scheduler verifies the Core digest
    and printed statements independently against the same inputs. -/
open Makoto.S1 Raw Full HostLive StaticFlow CellStep Constructor
open Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
open ServiceRows (Packet)
open ServiceRows.Ukehi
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
  if agrees a {a with rules := 1} || agrees a {a with entry := a.entry+1} ||
      agrees a {a with package := ""} || agrees a {a with goals := a.goals.tail} then
    bad "altered header or missing question"
  for ((i,owner),n) in a.bodies.zipIdx do
    if agrees a {a with bodies := a.bodies.eraseIdx n} ||
        agrees a {a with bodies := a.bodies.set n (i+1,owner)} ||
        agrees a {a with bodies := a.bodies.set n (i,"")} then bad "altered body"
  let mut swaps := 0
  for (g,n) in a.goals.zipIdx do
    for changed in [{g with id := g.id ++ "0"},{g with cls := "lemma"},
        {g with item := ""},{g with kind := "unknown"}] do
      if agrees a {a with goals := a.goals.set n changed} then bad g.id
    if let some next := a.goals[n+1]? then
      if g.item != next.item then
        let other := (a.goals.set n next).set (n+1) g
        if agrees a {a with goals := other} then bad "interchanged items"
        swaps := swaps+1
  let first::_ := a.goals | bad "no questions"
  let duplicate := {a with goals := first :: a.goals}
  if agrees duplicate duplicate then bad "nonunique identifier"
  let (i,g::rest)::_ := t.functions | bad "no first claim"
  let changed := t.functions.set 0 (i,{g with cls := .lemmaLaw}::rest)
  if supported p {t with functions := changed} || supported p {t with lemmas := [[]]} then
    bad "unexpected lemma"
  if p.package == "echo" then
    let some (.Refine r) := p.types.find? (fun x => x matches .Refine _) | bad "missing refinement"
    let altered := {r with pred := {r.pred with kind := .SelfValue}}
    if supported {p with types := p.types ++ [.Refine altered]} t then bad "unsupported refinement"
  return swaps

def main (paths : List String) : IO Unit := do
  let mut swaps := 0
  let mut empty := 0
  for (pack,bodies,goals) in [("gate",4,8),("files",3,16),("crypto",4,43),
      ("tls",5,119),("echo",16,233)] do
    let [file] := paths.filter (·.endsWith (pack ++ ".json")) | bad pack
    let bs := (← IO.FS.readBinFile file).data.toList
    let raw ← IO.FS.readFile ((System.FilePath.mk file).withExtension "ukehi")
    let observed ← IO.ofExcept (readObserved raw)
    let some (p,t,_) := observe bs observed | bad (pack ++ " mismatch")
    unless p.package == pack && observed.bodies.length == bodies &&
        observed.goals.length == goals && (claims t).length == goals do bad pack
    swaps := swaps + (← controls p t observed)
    empty := empty + t.functions.countP (fun r => r.2.isEmpty)
  unless swaps == 63 && empty == 3 do bad "body and item counts"
  IO.println "Ukehi matched all 419 ordered identifiers and 32 body records across five services. Refused every altered identifier and class, all 63 cross-item swaps, omitted bodies, duplicate identifiers and unsupported refinements."
