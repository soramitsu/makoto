import HostMixedPrintedPair

/-! Exercise the real Rust observer's text and metadata against the
    same release verifier as the declaration proof. Keep every item,
    its class and its identifier fixed during text mutations. -/
open Makoto.S1 WindowsContracts
open Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows
open Ukehi (Label Claim Line)
open Discharged.Binding (lookup)
open Discharged.Binding.QuestionText (render matchesText exampleKey)
set_option autoImplicit false
set_option maxRecDepth 8192

private def bad {α : Type} (msg : String) : IO α :=
  throw (IO.userError ("Ukehi questions " ++ msg))

private def malformed (raw : ByteArray) : IO Unit := do
  let some doc := String.fromUTF8? raw | bad "encoding"
  for changed in [doc ++ "\n",doc.replace "\"text\":" "\"text\":\"\",\"text\":",
      doc.replace "\"class\":" "\"unexpected\":",
      doc.replace "\"goal\":\"sha256:" "\"goal\":\"SHA256:"] do
    if (Discharged.Binding.QuestionText.decode changed.toUTF8.data.toList).isSome then
      bad "malformed observer"

private def table (dir : System.FilePath) : IO (List (List Raw.Full.Goal.Cert.Bytes)) := do
  if !(← (dir / "counts").pathExists) then return []
  let mut rows := []
  for (line,i) in (← IO.FS.lines (dir / "counts")).toList.zipIdx do
    let some count := line.toNat? | bad "invalid count"
    let mut row := []
    for j in [:count] do
      row := row ++ [(← IO.FS.readBinFile (dir / s!"{i}.{j}.cert")).data.toList]
    rows := rows ++ [row]
  return rows


private def route (name : String) (rows : List (List Raw.Full.Goal.Cert.Bytes)) : Route :=
  match name with
    | "gate" => Route.gate
    | "files" => .files
    | "tls" => .tls
    | "crypto" => .crypto
    | "pair" => .arrays Raw.Full.Goal.PairRows.rows
    | "fill" => .arrays Raw.Full.Goal.ArrayRecipe.Fill.rows
    | "mask" => .defined .mask
    | "workspace" => .defined .workspace
    | "search" => .defined .search
    | "ledger" => .defined .ledger
    | "codec" => .defined .codec
    | "divrem" => .defined .divrem
    | "octet" => .octet
    | _ => .scalar rows

private def changed (p : Schema.Program) (k : Label) (text : String) (g : Claim) : IO Unit := do
  let some other := render p (k,g) | bad ("unsupported change " ++ k.id)
  if matchesText [text] [other] then bad ("missed change " ++ k.id)

private def controls (p : Schema.Program) (t : Packet) (ls : List Line)
    (texts : List String) : IO (Nat × Nat) := do
  let mut binders := 0
  let mut facts := 0
  if ls.length != texts.length || matchesText texts texts.tail then bad "missing text"
  for ((k,g),text) in ls.zip texts do
    let [(found,_)] := lookup ls k.id | bad ("missing or repeated key " ++ k.id)
    unless decide (found = k) do bad k.id
    match g with
    | .example term => changed p k text (.example term.not)
    | .obligation goal =>
      changed p k text (.obligation {goal with claim := goal.claim.not})
      if let v::vs := goal.binders then
        let altered := {v with role := .window 100000}
        changed p k text (.obligation {goal with binders := altered :: vs})
        binders := binders + 1
      if let _::hs := goal.hyps then
        changed p k text (.obligation {goal with hyps := hs})
        facts := facts + 1
  unless p.examples.length == t.examples.length do bad "missing examples"
  for (e,qs) in p.examples.zip t.examples do
    for (r,j) in qs.zipIdx do
      let k := exampleKey e qs j r
      let [(_, .example term)] := lookup ls k.id | bad k.id
      unless decide (r.2 = term) do bad ("example index " ++ k.id)
    let some flipped := Raw.Full.Goal.ExampleGoals.transcript p {e with positive := !e.positive}
      | bad "unsupported sign"
    let some r := qs.getLast? | bad "no outcome"
    let some alt := flipped.getLast? | bad "no flipped outcome"
    let k := exampleKey e qs (qs.length-1) r
    let some original := render p (k,.example r.2) | bad "missing outcome text"
    changed p k original (.example alt.2)
  let term := Discharged.Binding.QuestionText.expr p [] 512 []
  if (term (.var (.free 0 .MathInt))).isSome || (term (.var (.bound 0))).isSome ||
      (term (.node (.Option .Bool) .some .nil)).isSome ||
      (term (.app (p.specFns.length+1000) .nil)).isSome ||
      (term (.app 0 (.int 1))).isSome || (term (.bin .bxor (.int 1) (.int 0))).isSome ||
      (Discharged.Binding.QuestionText.expr p [] 0 [] (.int 1)).isSome then bad "malformed term"
  return (binders,facts)

def main (paths : List String) : IO Unit := do
  let packages := ["echo","workspace","codec","crypto","divrem","files","fill",
    "gate","ledger","mask","octet","pair","search","tls","transfer"]
  unless paths.length == packages.length do bad "inputs"
  let mut count := 0
  let mut names := 0
  let mut hyps := 0
  let mut positive := 0
  let mut negative := 0
  for pack in packages do
    let [file] := paths.filter (fun f =>
      (System.FilePath.mk f).fileName == some (pack ++ ".json")) | bad pack
    let path := System.FilePath.mk file
    let some parent := path.parent | bad "parent"
    let bytes := (← IO.FS.readBinFile path).data.toList
    let raw ← IO.FS.readBinFile (path.withExtension "ukehi")
    if pack == "gate" then malformed raw
    let receipts ← if pack == "transfer" then table (parent / pack) else pure []
    let r := if pack == "echo" then Coverage.Transcript.Route.parent else
      Coverage.Transcript.Route.ordinary (route pack receipts)
    let some (doc,p,t,ls) := Discharged.Binding.QuestionText.pair bytes raw.data.toList r
      | bad (pack ++ " release or text")
    unless p.package == pack do bad "package"
    if pack == "echo" && (ls.length != 233 || doc.bodies.length != 16) then bad "Echo"
    let (n,h) ← controls p t ls doc.printed
    count := count + ls.length
    names := names + n
    hyps := hyps + h
    positive := positive + p.examples.countP (·.positive)
    negative := negative + p.examples.countP (!·.positive)
  unless (count,names,hyps,positive,negative) == (847,659,657,43,32) do bad "totals"
  IO.println "Matched 847 Ukehi question texts and unique lookups across 15 Windows releases, including 233 Echo questions. Detected 847 changed conclusions, 659 renamed binders, 657 missing hypotheses and 75 reversed example signs."
