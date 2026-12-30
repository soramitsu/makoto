import DataErasedCompoundEvidence
import DataErasedCompoundCases

/-! Canonical test receipts for a two-conclusion arithmetic lemma, a
    conditional argument and a direct caller. The identity fields are
    explicit fixture data. This test does not authenticate an Ofuda. -/
open Makoto.S1 Schema Raw Full Goal Erased Erased.Interleaved NativeProof
open Table.Compound Table.Compound.Cases
open Quantified.Cases (decl integer span)
set_option autoImplicit false
set_option maxRecDepth 8192

private def failed {α : Type} (why : String) : IO α := throw (IO.userError why)

private def bytes (p : Schema.Program) : IO (List UInt8) := do
  let some (n,w) := Windows.CoreBytes.encode 512 (Schema.encode p) | failed "Core encoding"
  return (List.range n).map fun j => (w >>> (8*j)).toUInt8

private def less (a b : Spec) : Spec := ⟨.Binary .Lt a b,.Bool,span⟩
private def value := atLocal 0 .MathInt
private def step := atLocal 1 .MathInt
private def plusStep (a : Spec) : Spec := ⟨.Binary .Add a step,.MathInt,span⟩
private def first := less value (plusStep value)
private def second := less value (plusStep (plusStep value))

private def arithmetic : Lemma :=
  ⟨⟨"main","step"⟩,[0,1],[varDecl "value" .MathInt,varDecl "step" .MathInt],
    [clause (less (integer "0") step)],[clause first,clause second],[],
    some [⟨.Assert first .Auto,0,span⟩],false,span⟩

private def chosenNumber : Spec := ⟨.If (atLocal 0) (integer "4") (integer "5"),.MathInt,span⟩

private def program (l := arithmetic) (arg := chosenNumber) (delta := "2")
    (checked := "1") (needed := "3") : Schema.Program :=
  let f := decl "service" [input] [
    stmt 0 (.Ghost (.Assert (less (integer "0") (integer checked)) .Auto)),
    stmt 1 (.Ghost (.LemmaCall 0 [arg,integer delta])),
    stmt 2 (.Return (some (.Const (.Bool true))))]
  let base := ValidatorBridge.Flow.Entry.Cases.pkg
    {f with requires := [clause (less (integer "1") (integer needed))], ensures := []}
  {base with package := "evidence",lemmas := [l],fns := base.fns ++ [{relay with ensures := []}]}

private def identities := ["main::step#s0.assert.1","main::step#d.lemma.1","main::step#d.lemma.2",
  "main::service#s0.assert.1","main::service#s1.precondition.1","main::call#s0.precondition.1"]
private def digest (i : Nat) := List.replicate 32 i.toUInt8

private def fixture (i : Nat) (name : String) (weight : BitVec 64 := 1) : Table.Receipts.File :=
  let goal := digest (i+1)
  let c : EvidenceReplay.Cert :=
    ⟨⟨"makoto-linear/4",digest 0,name,goal⟩,.direct,[],[],[],[[weight]],false⟩
  ⟨goal,EvidenceWire.render c⟩

private def organize (fs : List Table.Receipts.File) : Table.SourceProof.Proofs :=
  ⟨digest 0,[fs.take 3],[[],[],[],[],[],(fs.drop 3).take 2,fs.drop 5]⟩

private def roundTrip (path : System.FilePath) (wire : List UInt8) : IO (List UInt8) := do
  IO.FS.writeBinFile path ⟨wire.toArray⟩
  let actual := (← IO.FS.readBinFile path).data.toList
  unless actual == wire do failed s!"changed bytes in {path}"
  return actual

private def reject (bs : List UInt8) (proof : Table.SourceProof.Proofs) (why : String) : IO Unit := do
  if (verifyInferredFiles bs id id 64 8 proof).isSome then failed s!"accepted {why}"

def main : IO Unit := IO.FS.withTempDir fun dir => do
  let bs ← roundTrip (dir / "test.core") (← bytes (program))
  let fs ← identities.zipIdx.mapM fun (name,i) => do
    let f := fixture i name
    let wire ← roundTrip (dir / s!"{i}.cert") f.bytes
    return {f with bytes := wire}
  let proof := organize fs
  let some (p,rows) := verifyInferredFiles bs id id 64 8 proof | failed "receipt table"
  let some ds := LemmaQuestions.goals p 0 | failed "lemma questions"
  let some (5,gs) := rows[5]? | failed "service row"
  let some (6,caller) := rows[6]? | failed "caller row"
  unless (← bytes p) == bs && rows.length == 7 && ds.length == 3 && gs.length == 4 &&
    (gs.filter (·.cls == .lemmaLaw)).length == 2 && caller.length == 1 do failed "changed goals"
  unless (verifyFiles bs id id 64 8 proof (infer p rows)).isSome do failed "explicit substitution"
  if Table.Transfer.discharged p (fun _ _ _ => Table.Transfer.Actual.slot) rows then
    failed "identity substitution"
  if (verifyInferredFiles bs id id 64 0 proof).isSome then failed "unfunded substitution"
  if (verifyInferredFiles bs (fun _ => 0) id 64 8 proof).isSome then failed "invalid call graph"
  for (name,i) in identities.zipIdx do
    let some f := fs[i]? | failed "missing file"
    reject bs (organize (fs.set i (fixture i name 0))) s!"zero arithmetic weight {i}"
    reject bs (organize (fs.set i (fixture i (name ++ "x")))) s!"changed name {i}"
    reject bs (organize (fs.set i {f with goal := digest 99})) s!"changed goal digest {i}"
    reject bs (organize (fs.set i {f with bytes := f.bytes.dropLast})) s!"truncated bytes {i}"
  reject bs {proof with base := digest 1} "changed base"
  reject bs {proof with lemmas := []} "no declarations"
  reject bs {proof with functions := proof.functions.dropLast} "no caller"
  let [a,b,c,d,e,f] := fs | failed "receipt count"
  reject bs (organize [a,c,b,d,e,f]) "swapped conclusion ordinals"
  reject bs (organize [a,b,c,e,d,f]) "swapped service files"
  reject bs (organize (fs ++ fs.take 1)) "trailing receipt"
  reject bs (organize fs.dropLast) "missing receipt"
  reject (← bytes (program {arithmetic with body := some [⟨.Assert (less step step) .Auto,0,span⟩]}))
    proof "false lemma assertion"
  reject (← bytes (program {arithmetic with ensures := [clause first,clause (less step step)]}))
    proof "false second conclusion"
  reject (← bytes (program (delta := "0"))) proof "false lemma precondition"
  reject (← bytes (program (checked := "0"))) proof "false service assertion"
  reject (← bytes (program (needed := "1"))) proof "false caller precondition"
  reject (← bytes (program (arg := decision))) proof "wrong argument type"
  IO.println "6 direct receipt files, 3 declaration and 5 function goals, 2 inferred call laws"
  IO.println "24 rejected file edits, 7 table edits, 6 source edits, 3 substitution or rank refusals"
