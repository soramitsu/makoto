import DataCompoundClosed
import DataErasedCompoundCases
import DataRankedPhaseCases

/-! Branches, caller and lemma laws combined with a recursive pair. -/
open Makoto.S1 Schema Raw Full Goal Erased Erased.Interleaved NativeProof
open Table.Compound.Cases
open Quantified.Cases (span integer)
set_option autoImplicit false
set_option maxRecDepth 8192

private def failed {α : Type} (why : String) : IO α := throw (IO.userError why)

private def bytes (p : Schema.Program) : IO (List UInt8) := do
  let some (n,w) := Windows.CoreBytes.encode 512 (Schema.encode p) | failed "Core encoding"
  return (List.range n).map fun j => (w >>> (8*j)).toUInt8

private def solved := Table.Compound.Recursive.Resolution.phases ⟨fun _ => 0,fun _ => 0⟩ 2
private def ranked (p : Schema.Program) : Schema.Program :=
  {p with specFns := Ranked.Phase.Cases.good.specFns}

private def nested (i : Nat) (r w : Bool) (neg := false) : Schema.Program :=
  let k := Quantified.Cases.proof (Quantified.Cases.cases r w)
  let t := Ranked.Phase.Cases.call 0 (integer "7")
  let u := Ranked.Phase.Cases.call i (integer "7")
  let atom := if i == 0 then t else u
  let goal := if neg then Ranked.Phase.Cases.prop (.Not atom) else atom
  let f := Quantified.Cases.decl "test" [Quantified.Cases.arg]
    [stmt 0 (.Ghost k),stmt 4 (.Ghost (.Assert goal .Auto)),
     stmt 5 (.Return (some (.Const (.Bool true))))]
  let base := ValidatorBridge.Flow.Entry.Cases.pkg f
  ranked {base with fns := base.fns ++ [Quantified.Cases.caller]}

private def claims (other : String) : Schema.Program :=
  let less : Spec := ⟨.Binary .Lt (integer "0") (integer other),.Bool,span⟩
  let f := Quantified.Cases.decl "service" [input]
    [stmt 0 (.Ghost (.Assert less .Auto)),
     stmt 1 (.Return (some (.Const (.Bool true))))]
  ranked (ValidatorBridge.Flow.Entry.Cases.pkg {f with ensures := []})

private def file (site : Nat) (weight : BitVec 64) : Table.Receipts.File :=
  let base := List.replicate 32 (0 : UInt8)
  let goal := List.replicate 32 (1 : UInt8)
  let c : EvidenceReplay.Cert :=
    ⟨⟨"makoto-linear/4",base,s!"main::service#s{site}.assert.1",goal⟩,.direct,[],[],[],[[weight]],false⟩
  ⟨goal,EvidenceWire.render c⟩

private def checkFiles (bs : List UInt8) (fs : List Table.Receipts.File) :=
  let proof : Table.SourceProof.Proofs :=
    ⟨List.replicate 32 0,[],[[],[],[],[],[],fs]⟩
  (Table.Compound.Recursive.files bs id solved 64 8 proof).isSome

private def receipts : IO Unit := do
  let bs ← bytes (claims "1")
  let f := file 0 1
  unless checkFiles bs [f] do failed "receipt"
  if checkFiles (← bytes (claims "0")) [f] then failed "false claim"
  for fs in [[],[f,f],[file 1 1],[file 0 0],[{f with bytes := f.bytes.dropLast}]] do
    if checkFiles bs fs then failed "bad receipt"
  IO.println "Checked one file and rejected six changes."

private def passes (bs : List UInt8) (bound := 64) :=
  (Table.Compound.Recursive.prove bs id solved 64 8 bound).isSome

def main : IO Unit := do
  let bs ← bytes (ranked examplePkg)
  let some (_,rows) := Table.Compound.Recursive.verify bs id solved 64 8 | failed "inferred call"
  unless rows.map (·.2.length) == [0,0,0,0,0,6,1] && passes bs 0 do failed "call rows"
  if (Table.Compound.Recursive.verify bs id (.layers id) 64 8).isSome then failed "cyclic levels"
  if (Table.Compound.Recursive.verify bs (fun _ => 0) solved 64 8).isSome then failed "caller level"
  if (Table.Compound.Recursive.verify bs id solved 64 0).isSome then failed "unchecked substitution"
  for r in [false,true] do
    for w in [false,true] do
      for neg in [false,true] do
        let i := if neg then 1 else 0
        let source := nested i r w neg
        let raw ← bytes source
        let some (p,actual) := Table.Compound.Recursive.prove raw id solved 64 8 64
          | failed "recursive predicate"
        unless (← bytes p) == raw && actual.map (·.2.length) == [0,0,0,0,0,5,1] do
          failed "original program"
        if passes raw 2 || passes raw.dropLast then failed "truncated evaluation or bytes"
        if passes (← bytes (nested (1-i) r w neg)) then failed "opposite predicate"
        if (Table.Compound.Recursive.verify raw id solved 64 8).isSome then failed "unused computation"
        for defs in [Ranked.Phase.Cases.cycle,Ranked.Phase.Cases.group 1 .Gt "0"] do
          if passes (← bytes {source with specFns := defs.specFns}) then failed "unfounded cycle"
  IO.println "Checked seven call rows and eight quantified recursive cases with both predicate polarities."
  IO.println "Rejected changed calls, cycles, truncated inputs, short bounds and false predicates."
  receipts
