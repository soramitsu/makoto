import LocalCCandidate
import LocalCDecision

/-!
The candidate log contains every byte of the vector used by the decision,
regardless of whether the comparison itself reads those bytes. Both logs
append to their previous logical contents. No stream other than the
lookup and shared transfer streams is touched.
-/
namespace NativeProof.LocalCCandidate
open LocalCFrame (Byte Memory value window)
open LocalCEvaluation (Policy Files put)
open LocalCTransferLog (Clock)
open LocalCImages (scalar textOut)
open LocalCGuardLog (send marked lead marker)
open LocalCLookupIO (next afterLF)
open LocalStdioEffects (logical write flush)
open LocalCPrint (output)
open LocalCDecision (data)

def bodyText (bytes : List Byte) :=
  bytes.flatMap fun b => output (single b.val)

def candidateLine (m : Memory) (c : Clock) (index addr : Nat) :=
  output (lead c 75) ++ output (single index) ++ output (fields addr (metadata m addr)) ++
    bodyText (data m addr) ++ [10]

def queryLine (m : Memory) (c : Clock) (addr : Nat) :=
  output (lead c 81) ++ output (fields addr (metadata m addr)) ++ [10]

variable {p : Policy} {m : Memory} {f : Files} {c : Clock} {ptr i n d addr index : Nat}

private theorem printed (p : Policy) (f : Files) (ps : List LocalStdioForward.Piece) :
    logical (send p f 5 ps 5) = logical (f 5) ++ output ps := by
  simp [send, put, logical, write, flush, List.append_assoc]

private theorem ended (p : Policy) (f : Files) :
    logical (next p f 5) = logical (f 5) ++ [10] := by
  simp [next, afterLF, put, logical, write, flush, List.append_assoc]

private theorem markedLookup (p : Policy) (f : Files) (c : Clock) (tag : Int) :
    logical (marked p f c tag 5) = logical (f 5) ++ output (lead c tag) := by
  rw [marked,printed]
  rfl

private theorem cells (m : Memory) (ptr i n : Nat) :
    (window m ⟨ptr+i,n+1⟩).map value = value (m (ptr+i)) ::
      (window m ⟨ptr+(i+1),n⟩).map value := by
  simp only [window,List.range_succ_eq_map,List.map_cons,List.map_map,Nat.add_zero]
  congr 1
  apply List.map_congr_left
  intro j _
  simp only [Function.comp_apply]
  rw [show ptr+i+j.succ = ptr+(i+1)+j by omega]

theorem bodyOutput (p : Policy) (m : Memory) (ptr n i : Nat) (f : Files) :
    logical (emitN p m ptr n i f 5) =
      logical (f 5) ++ bodyText ((window m ⟨ptr+i,n⟩).map value) := by
  induction n generalizing i f with
  | zero => simp [emitN, bodyText, window]
  | succ n ih =>
    have byte : scalar m (ptr+i) 1 = (value (m (ptr+i))).val := by
      simp [scalar, LocalCTest.little, window]
    rw [emitN,ih,printed,byte,cells]
    simp only [bodyText,List.flatMap_cons,List.append_assoc]

theorem candidateOutput (p : Policy) (m : Memory) (f : Files) (c : Clock) (index addr : Nat) :
    logical (candidateOut p m f c index addr 5) = logical (f 5) ++ candidateLine m c index addr := by
  simp only [candidateOut,ended,bodyOutput,vectorOut,printed,markedLookup,candidateLine,
    Nat.add_zero, data, List.append_assoc]

theorem queryOutput (p : Policy) (m : Memory) (f : Files) (c : Clock) (addr : Nat) :
    logical (queryOut p m f c addr 5) =
      (if c.row = 1 then [] else logical (f 5)) ++ queryLine m c addr := by
  simp only [queryOut,ended,vectorOut,printed,markedLookup,queryLine,List.append_assoc]
  split <;> rfl

private theorem other (p : Policy) (m : Memory) (ptr n i : Nat) (f : Files) (ne : d ≠ 5) :
    emitN p m ptr n i f d = f d := by
  induction n generalizing f i with
  | zero => rfl
  | succ n ih =>
    rw [emitN,ih]
    simp [send,put,ne]

theorem candidateOther (ne : d ≠ 5) :
    candidateOut p m f c index addr d = marked p f c 75 d := by
  simp only [candidateOut,next,afterLF,put,if_neg ne,other _ _ _ _ _ _ ne,vectorOut,send]

theorem queryOther (ne : d ≠ 5) :
    queryOut p m f c addr d = marked p f c 81 d := by
  simp only [queryOut,next,afterLF,put,if_neg ne,vectorOut,send]
  by_cases first : c.row = 1 <;> simp [marked,send,textOut,LocalCHex.emit,put,ne,first]

theorem transferOutput (p : Policy) (f : Files) (c : Clock) (tag : Int) :
    logical (marked p f c tag 4) = logical (f 4) ++ output (marker c tag) ++ [10] := by
  simp [marked,send,textOut,LocalCHex.emit,put,write,flush,logical,List.append_assoc]

theorem unchanged (notLookup : d ≠ 5) (notTransfer : d ≠ 4) :
    candidateOut p m f c index addr d = f d ∧ queryOut p m f c addr d = f d := by
  rw [candidateOther notLookup,queryOther notLookup]
  simp [marked,send,textOut,LocalCHex.emit,put,notLookup,notTransfer]

run_cmd do
  checkNativeProofAxioms ``bodyOutput
  checkNativeProofAxioms ``candidateOutput
  checkNativeProofAxioms ``queryOutput
  checkNativeProofAxioms ``candidateOther
  checkNativeProofAxioms ``queryOther
  checkNativeProofAxioms ``transferOutput
  checkNativeProofAxioms ``unchanged

end NativeProof.LocalCCandidate
