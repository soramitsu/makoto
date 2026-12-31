import DataErasedCompoundRelease
import DataErasedCompoundCases

/-! A synthetic Ofuda projection and raw direct certificates for an
    arithmetic lemma instantiated at a conditional expression. The controls
    rebuild the identities after selected edits to isolate each check. -/
open NativeProof Makoto.S1 Schema Raw Full Goal Erased Erased.Interleaved
open Table.Compound Table.Compound.Cases CoreVC.Native
open Quantified.Cases (decl span integer)
set_option autoImplicit false
set_option maxRecDepth 65536

private def failed {α : Type} (why : String) : IO α := throw (IO.userError why)

private def encodeJson (doc : CoreJson.J) : IO (List UInt8) := do
  let some (n,w) := Windows.CoreBytes.encode 512 doc | failed "JSON encoding"
  return (List.range n).map fun i => (w >>> (8*i)).toUInt8

private def lessThan (a b : Spec) : Spec := ⟨.Binary .Lt a b,.Bool,span⟩

private def source (d := "2") : Schema.Program :=
  let x := atLocal 0 .MathInt
  let k := atLocal 1 .MathInt
  let addK := fun a => Spec.mk (.Binary .Add a k) .MathInt span
  let l : Lemma := ⟨⟨"main","grow"⟩,[0,1],[varDecl "amount" .MathInt,varDecl "width" .MathInt],
    [clause (lessThan (integer "0") k)],
    [clause (lessThan x (addK x)),clause (lessThan x (addK (addK x)))],[],some [],false,span⟩
  let actual : Spec := ⟨.If (atLocal 0) (integer "7") (integer "3"),.MathInt,span⟩
  let f := decl "check" [input] [stmt 0 (.Ghost (.LemmaCall 0 [actual,integer d])),
    stmt 1 (.Return (some (.Const (.Bool true))))]
  let base := ValidatorBridge.Flow.Entry.Cases.pkg {f with ensures := []}
  {base with package := "identity",lemmas := [l]}

open CoreJson
open EvidenceReplay (Bytes)

private def hash (domain : String) (bytes : Bytes) : IO Bytes := do
  let some result := SHA256.tagged domain bytes | failed "hash size"
  return result

private def label (digest : Bytes) : J :=
  .str ("sha256:" ++ String.join (digest.map (fun b => EvidenceWire.byteHex b.toNat)))

private def statements (d : String) : List (String × String × String) :=
  let binders := "∀ (x0_amount : Int) (x0_width : Int),\n  (h1 : (0 : Int) < x0_width) →\n  "
  [("main::grow#d.lemma.1","lemma",binders ++ "x0_amount < (x0_amount + x0_width)"),
   ("main::grow#d.lemma.2","lemma",binders ++ "x0_amount < ((x0_amount + x0_width) + x0_width)"),
   ("main::check#s0.precondition.1","precondition","∀ (x0_input : Bool),\n  (0 : Int) < (" ++ d ++ " : Int)")]

private def sample (target : String) (d := "2") (weight : BitVec 64 := 1)
    (edit : String := "") : IO Release.Input := do
  let prelude := Release.utf8 "synthetic prelude"
  let core ← encodeJson (Schema.encode (source d))
  let build := label (← hash "fixture" (Release.utf8 "build"))
  let pre ← hash "prelude" prelude
  let ds ← hash "definitions" Release.definitions
  let pr := label pre
  let defs := label ds
  let items ← (statements d).mapM fun (name,cls,s) => do
    let statement := if edit == "statement" then s ++ " " else s
    let text := "{\"definitions\":" ++ EvidenceWire.hashString ds ++ ",\"prelude\":" ++
      EvidenceWire.hashString pre ++ ",\"rules\":2,\"statement\":" ++ EvidenceWire.quoted statement ++ "}"
    let goal ← hash "goal" (Release.utf8 text)
    return (if edit == "id" then name ++ "x" else name,
            if edit == "class" then "postcondition" else cls,goal)
  let goals := items.map fun (name,_,goal) => J.arr [.str name,label goal]
  let base ← hash "base" (← encodeJson (.obj [("definitions",defs),("goals",.arr goals),
    ("kernel",build),("prelude",pr),("support",.arr [])]))
  let payloads ← items.mapM fun (name,cls,goal) => do
    let c : EvidenceReplay.Cert := ⟨⟨"makoto-linear/4",base,name,goal⟩,.direct,[],[],[],[[weight]],false⟩
    let wire := EvidenceWire.render c
    let ev := label (← hash "evidence" wire)
    let row := J.obj [("axioms",.arr []),("class",.str cls),("depends_on",.arr []),
      ("evidence",ev),("goal",label goal),("id",.str name),("span",.str "fixture:1:1"),
      ("status",.str "proved")]
    return (row,wire)
  let tool := J.obj [("build",build),("kernel",.obj [("build",build),("name",.str "makoto-linear"),
    ("version",.str "4")]),("makoto",.str "0.2.0"),("portfolio",.str "linear-elimination/4"),
    ("prelude",pr),("saniwa_profile",.str "makoto-linear/4"),("ukehi_rules",.nat 2)]
  let summary := J.obj [("assumed",.nat 0),("open",.nat 0),("proved",.nat 3),("total",.nat 3)]
  let pkg := J.obj [("kind",.str "bin"),("name",.str (if edit == "name" then "other" else "identity"))]
  let ledger ← encodeJson (.obj [("assumptions",.arr []),("base",label base),
    ("codegen",.obj [("target",.str target)]),("core",label (← hash "core" core)),
    ("definitions",defs),("edition",.str "2027"),("obligations",.arr (payloads.map Prod.fst)),
    ("ofuda",.nat 1),("package",pkg),("stage",.str "S0"),("summary",summary),("toolchain",tool)])
  return ⟨core,ledger,prelude,payloads.map Prod.snd⟩

private def rejected (x : Release.Input) (reason : String) : IO Unit := do
  if (Release.verify x id id 64 8).isSome then failed s!"accepted {reason}"

private def synthetic : IO Unit := do
  let arm := "aarch64-pc-windows-msvc"
  let x64 := "x86_64-pc-windows-msvc"
  let x ← sample x64
  for packet in [x,← sample arm] do
    let some (p,rows) := Release.verify packet id id 64 8 | failed "full replay"
    let some q := Release.questions p rows | failed "statements"
    unless q.all.map (fun g => (g.id,g.kind,g.render)) == statements "2" &&
      ((rows.flatMap Prod.snd).filter (·.cls == .lemmaLaw)).length == 2 do failed "changed coverage"
  rejected {x with core := x.core ++ [32]} "Core suffix"
  rejected {x with ofuda := x.ofuda ++ [32]} "Ofuda suffix"
  rejected {x with prelude := x.prelude ++ [32]} "prelude edit"
  rejected {x with files := x.files.reverse} "receipt order"
  rejected {x with files := x.files.dropLast} "missing receipt"
  rejected {x with files := x.files ++ x.files.take 1} "trailing receipt"
  rejected (← sample "x86_64-unknown-linux-gnu") "non-Windows target"
  for edit in ["statement","id","class","name"] do
    let changed ← sample x64 (edit := edit)
    unless (Release.authenticate changed).isSome do failed s!"unbound {edit} control"
    rejected changed edit
  for changed in [← sample x64 (weight := 0),← sample x64 (d := "0")] do
    let some h := Release.authenticate changed | failed "recomputed envelope"
    let some (p,rows) := Quantified.inspectAt changed.core id id 64 | failed "recomputed Core"
    let some q := Release.questions p rows | failed "recomputed statement"
    unless decide (Release.Aligned p q h) do failed "recomputed statement identity"
    let proof := Release.distribute changed q h
    if Table.SourceProof.declarations p proof.base proof.lemmas &&
       Table.Receipts.complete proof.base p proof.functions (Table.SourceProof.regular rows) then
      failed "accepted invalid arithmetic"
    rejected changed "unsound evidence"
  IO.println "2 synthetic target ledgers, 3 direct receipts and 2 inferred laws each, 13 refusals"

private def readFile (path : System.FilePath) : IO Bytes := do
  return (← IO.FS.readBinFile path).data.toList

/-- The staged programs have extra host and example goals. Check the
    identities and require the scalar-only route to remain closed. -/
private def staged (dir pre : System.FilePath) : IO Unit := do
  let prelude ← readFile pre
  for arch in ["x86_64","aarch64"] do
    for name in ["gate","files"] do
      let root := dir / arch / name
      let core ← readFile (dir / "inputs" / s!"{name}.json")
      let ledger ← readFile (root / "ofuda")
      let some h := Release.decode ledger | failed s!"{arch}/{name} profile"
      let files ← (List.range h.header.entries.length).mapM fun i => readFile (root / s!"{i}.cert")
      let x : Release.Input := ⟨core,ledger,prelude,files⟩
      unless h.header.target == arch ++ "-pc-windows-msvc" && h.header.package == name &&
        (Release.authenticate x).isSome do failed s!"{arch}/{name} identity"
      let some j := Raw.jsonAt (core.length+1) core | failed "staged JSON"
      let some p := Schema.decode j | failed "staged Core"
      if p.examples.isEmpty || p.package != name then failed "expected a package with examples"
      rejected x "host program with examples"
      IO.println s!"{arch}/{name} matched {files.length} file identities, full scalar proof refused"

def main (args : List String) : IO Unit := do
  match args with
  | [] => synthetic
  | ["--staged",dir,pre] => staged dir pre
  | _ => failed "expected no arguments or --staged DIRECTORY PRELUDE"
