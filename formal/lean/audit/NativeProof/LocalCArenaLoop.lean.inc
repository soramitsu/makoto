import LocalCArenaPrint
import LocalCSnapshotBytes

/-!
Every event_count test is a fresh read, including the one on loop
exit. Running out of fuel while the guard is true stops execution.
The journal bound supplies enough iterations for both input events
and both releases, regardless of which vectors are empty.
-/
namespace NativeProof.LocalCArena
open LocalCFrame (Memory Visible Byte)
open LocalCEvaluation (Event Inserts)
open LocalCHash (load loadInserts joinInserts readEvent)
open LocalCLookupIO (seq)
open LocalCPrepare (count Static)
open LocalCRecord (Code)
open LocalCReleaseIds (Trace)
open LocalCSnapshot (bytes part bytes_append)

def walk (v : Visible) (audit : Bool) : Nat → Nat → Code
  | 0, i => load v 888 8 fun tick => if i < tick then .stop else .done ()
  | fuel+1, i => load v 888 8 fun tick =>
      if i < tick then seq (printAt v audit i) (walk v audit fuel (i+1)) else .done ()

def pass (m : Memory) (key val : List Byte) : Nat → Nat → List Event
  | _, 0 => [readEvent m 888 8]
  | i, n+1 => readEvent m 888 8 :: (actions m i (line key val i) ++ pass m key val (i+1) n)

def events (m : Memory) (key val : List Byte) :=
  pass m key val 0 (count key val + count key val)

def rendered (key val : List Byte) := (rows key val).flatMap fun e => LocalCPrint.output (pieces e)

variable {v : Visible} {m : Memory} {key val : List Byte}

theorem walkInserted (v : Visible) (fuel i : Nat) :
    Inserts v (walk v false fuel i) (walk v true fuel i) := by
  induction fuel generalizing i with
  | zero =>
    simp only [walk]
    apply loadInserts
    intro n
    split
    · exact .stop
    · exact .done
  | succ fuel ih =>
    simp only [walk]
    apply loadInserts
    intro n
    split
    · exact joinInserts (printInserted ..) (ih _)
    · exact .done

theorem walked (s : Static v m) (j : Journal v m key val) (fuel i n : Nat)
    (left : count key val + count key val = i+n) (room : n ≤ fuel) :
    Trace m (walk v false fuel i) (walk v true fuel i) (pass m key val i n) := by
  induction fuel generalizing i n with
  | zero =>
    have eq : n = 0 := by omega
    subst n
    simp only [walk,pass]
    apply Trace.read j.tick
    rw [if_neg (by omega : ¬ i < count key val + count key val)]
    exact Trace.done
  | succ fuel ih =>
    cases n with
    | zero =>
      simp only [walk,pass]
      apply Trace.read j.tick
      simp only [if_neg (by omega : ¬ i < count key val + count key val)]
      exact Trace.done
    | succ n =>
      have inside : i < count key val + count key val := by omega
      have bound := j.bound
      obtain ⟨entry,small,size⟩ := j.records i inside
      simp only [walk,pass]
      apply Trace.read j.tick
      simp only [if_pos inside]
      exact (printed s (by omega) entry small size).thenDo (ih (i+1) n (by omega) (by omega))

theorem walkTrace (s : Static v m) (j : Journal v m key val) :
    Trace m (walk v false 4 0) (walk v true 4 0) (events m key val) :=
  walked s j 4 0 _ (by omega) (by have h := j.bound;omega)

theorem passBytes (j : Journal v m key val) (i n : Nat)
    (left : count key val + count key val = i+n) :
    bytes 3 (pass m key val i n) =
      ((List.range' i n).map (line key val)).flatMap (fun e => LocalCPrint.output (pieces e)) ∧
    bytes 2 (pass m key val i n) = [] := by
  induction n generalizing i with
  | zero => simp [pass,bytes,part,readEvent]
  | succ n ih =>
    obtain ⟨old,quiet⟩ := ih (i+1) (by omega)
    obtain ⟨_,small,size⟩ := j.records i (by omega)
    have printed := (fits small size).1
    simp only [pass,List.range'_succ,List.map_cons,List.flatMap_cons]
    unfold bytes at old quiet ⊢
    simp only [actions,List.cons_append,List.nil_append,List.flatMap_cons,readEvent,part,
      sent,LocalStdioForward.payload,LocalStdioForward.bypass,printed,old,quiet]
    simp

theorem walkBytes (j : Journal v m key val) :
    bytes 3 (events m key val) = rendered key val ∧ bytes 2 (events m key val) = [] := by
  unfold rendered rows events
  rw [List.range_eq_range']
  exact passBytes j 0 _ (by omega)

run_cmd do
  checkNativeProofAxioms ``walkInserted
  checkNativeProofAxioms ``walked
  checkNativeProofAxioms ``walkTrace
  checkNativeProofAxioms ``passBytes
  checkNativeProofAxioms ``walkBytes

end NativeProof.LocalCArena
