import HostMixedOrdered

/-! Exercise the combined service route on the fifteen-file input set.
    Refuse missing bodies even when they carry no questions. -/
open Makoto.S1 Raw Full Goal HostLive StaticFlow CellStep Constructor
open Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript
open ServiceRows (Packet Service)
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Ordered service questions " ++ msg))

private def casesToCheck : List (String × Service × List (Nat × Nat) × Nat × Nat) :=
  [("gate",.gate,[(5,2),(6,0),(7,1),(8,1)],0,4),
   ("files",.files,[(5,1),(6,8),(7,3)],0,4),
   ("crypto",.crypto,[(5,5),(6,13),(7,8),(8,0)],3,14),
   ("tls",.tls,Tls.counts,0,20),
   ("echo",.echo,EchoProgram.counts,4,40)]

private def controls (t : Packet) : IO Unit := do
  unless ServiceRows.same t t do bad "original"
  if ServiceRows.same t {t with functions := t.functions.reverse} ||
      ServiceRows.same t {t with lemmas := [[]]} then bad "changed body order or extra lemma"
  for ((i,gs),j) in t.functions.zipIdx do
    if ServiceRows.same t {t with functions := t.functions.eraseIdx j} ||
        ServiceRows.same t {t with functions := t.functions.set j (i+1,gs)} then
      bad s!"changed slot {i}"
    if let g::rest := gs then
      let altered := {g with claim := g.claim.not}
      if ServiceRows.same t {t with functions := t.functions.set j (i,altered::rest)} ||
          ServiceRows.same t {t with functions := t.functions.set j (i,g::gs)} then
        bad s!"changed or duplicated claim at {i}"
  for (group,i) in t.specs.zipIdx do
    for (q,j) in group.zipIdx do
      let changed := group.set j {q with refinement := !q.refinement}
      if ServiceRows.same t {t with specs := t.specs.set i changed} then bad "changed specification tag"
  for (group,i) in t.examples.zipIdx do
    let (kind,v)::_ := group | bad "empty example"
    let other := if kind == .example then .refinement else ExampleGoals.Kind.example
    if ServiceRows.same t {t with examples := t.examples.set i (group.set 0 (other,v))} then
      bad "changed example tag"

def main (paths : List String) : IO Unit := do
  let mut bodies := 0
  let mut empty := 0
  let mut questions := 0
  let mut examples := 0
  let mut specs := 0
  for (name,kind,labels,ns,ne) in casesToCheck do
    let [file] := paths.filter (·.endsWith (name ++ ".json")) | bad name
    let bs := (← IO.FS.readBinFile file).data.toList
    let some (p,t) := ServiceRows.read bs kind | bad (name ++ " release")
    unless p.package == name && Tls.labels t.functions == labels && t.lemmas.isEmpty &&
        t.specs.flatten.length == ns && t.examples.flatten.length == ne do bad (name ++ " shape")
    controls t
    if (ServiceRows.check [0] kind t).isSome then bad (name ++ " malformed bytes")
    bodies := bodies + t.functions.length
    empty := empty + t.functions.countP (fun row => row.2.isEmpty)
    questions := questions + (t.functions.map Prod.snd).flatten.length
    specs := specs + ns
    examples := examples + ne
  unless bodies == 32 && empty == 3 && questions == 330 && specs == 7 && examples == 82 do
    bad "totals"
  IO.println "Five services checked 32 bodies, 330 function questions, 7 specification questions and 82 example questions. Refused every omitted body, including 3 empty rows, altered claims, tags and malformed bytes."
