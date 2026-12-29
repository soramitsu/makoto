import Sha512FinalProgress
import Lean
open Norito.Native.Flow Sha512FinalProgress
namespace Sha512FinalRebound
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def newEnv : Env := ⟨@0@⟩
def words : Array Nat := #[@1@]
def compressed : List Nat := [@2@]
theorem sameCompressor : Norito.Native.FixedRounds.lift compressed = some CompressorSha512.machine := by decide +kernel
def projected := (List.range words.size).mapM (liftOne newEnv @3@ @4@ words)
theorem sameControl : projected = some program.toList := by decide +kernel
theorem widthLiterals : widthAddress @5@ words[15]! words[16]! = some @6@ ∧
    ([0,8,16].map (fun n => le (((@7@ : List Nat).drop n).take 8))) = [48,64,28] := by decide +kernel
theorem typedLoads : words[11]! = 0xf9400434 ∧ words[12]! = 0xb9400008 ∧ words[17]! = 0xf8687928 ∧
    words[22]! = 0x52800408 ∧ words[43]! = 0xf9406676 ∧ words[44]! = 0x92401ad7 := by decide +kernel
theorem preservesLive : preserved words 12 161 20 [] ∧ preserved words 45 56 23 [] ∧
    preserved words 112 161 8 [158] ∧ preserved words 119 146 10 [145] := by decide +kernel
theorem nativeFinishes (tag : Fin 4) (capacity consumed : BitVec 64) (guardSame : Bool) :
    let c := classify tag capacity consumed guardSame
    Norito.Native.FixedRounds.lift compressed = some CompressorSha512.machine ∧
    ∃ r, Runs (projected.getD []).toArray c initial r ∧ r.cost ≤ caseLimit c ∧
      r.ending = expectedEnding guardSame ∧ r.calls = (if c.accepted then if c.pad == .early then 1 else 2 else 0) := by
  refine ⟨sameCompressor,?_⟩
  simpa only [sameControl,Option.getD_some,Array.toArray_toList] using (caseFinishes tag capacity consumed guardSame)
open Lean in
run_cmd do
  for a in ← collectAxioms ``nativeFinishes do
    unless #[`propext,`Classical.choice,`Quot.sound].contains a do
      throwError "unexpected axiom {a}"
#print axioms nativeFinishes
end Sha512FinalRebound
