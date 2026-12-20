import LocalCReleaseIdsFilter
import LocalCSnapshotBytes

/-!
The part of record_snapshot preceding the assignment to ndrops. There
are four complete passes over the same records. Each ends in a fresh
false guard even for the empty journal. The resulting stderr fields
depend only on the number of inputs that owned storage.
-/
namespace NativeProof.LocalCReleaseIds
open LocalCFrame (Memory Visible Byte)
open LocalCEvaluation (Inserts)
open LocalCPrepare (Static count)
open LocalCCleanup (Outcome)
open LocalCRecord (Code Runs text retainSeq)
open LocalCLookupIO (seq)
open LocalCSnapshotIO (puts putsInserts)
open LocalCSnapshot (bytes)

def label : Group → String
  | .inside => ",\"inside\":"
  | .caller => ",\"caller\":"
  | .retired => ",\"retired\":"

def field (v : Visible) (audit : Bool) (g : Group) :=
  seq (puts audit (label g)) (releaseIds v audit g)

def report (v : Visible) (audit : Bool) :=
  seq (scan v (validate v) 2 0 true)
    (seq (field v audit .inside) (seq (field v audit .caller) (field v audit .retired)))

def fieldEvents (m : Memory) (n : Nat) (g : Group) :=
  textEvent (label g) :: releases m n g

def events (m : Memory) (n : Nat) :=
  pass m (activeRead m) 0 n ++
    (fieldEvents m n .inside ++ (fieldEvents m n .caller ++ fieldEvents m n .retired))

def contents : Nat → String
  | 0 => ",\"inside\":[],\"caller\":[],\"retired\":[]"
  | 1 => ",\"inside\":[1],\"caller\":[],\"retired\":[]"
  | _ => ",\"inside\":[1,2],\"caller\":[],\"retired\":[]"

variable {v : Visible} {m : Memory} {n : Nat} {key val : List Byte}

theorem reportInserts (v : Visible) : Inserts v (report v false) (report v true) := by
  have h (g : Group) : Inserts v (field v false g) (field v true g) :=
    retainSeq (putsInserts (label g)) (releaseInserts v g)
  exact retainSeq (scanInserts (validateKept v) 2 0 true)
    (retainSeq (h .inside) (retainSeq (h .caller) (h .retired)))

theorem fieldTrace (entries : Journal v m n) (g : Group) :
    Trace m (field v false g) (field v true g) (fieldEvents m n g) :=
  (Trace.putText (label g) (by cases g <;> simp [label,text])
    (by cases g <;> simp [label,text])).thenDo (releaseTrace entries g)

theorem reportTrace (s : Static v m) (done : Outcome v m key val)
    (bk : key.length ≤ 8) (bv : val.length ≤ 8) :
    Trace m (report v false) (report v true) (events m (count key val)) := by
  have entries := journal s done bk bv
  have test := scanTrace entries (validateTrace entries)
    2 0 _ (Nat.zero_add _).symm entries.limit
  exact test.thenDo ((fieldTrace entries .inside).thenDo
    ((fieldTrace entries .caller).thenDo (fieldTrace entries .retired)))

theorem reportOK (s : Static v m) (done : Outcome v m key val)
    (bk : key.length ≤ 8) (bv : val.length ≤ 8) :
    Inserts v (report v false) (report v true) ∧ Runs m (report v false) (report v true) :=
  ⟨reportInserts v,(reportTrace s done bk bv).runs⟩

theorem reportBytes (m : Memory) (n : Nat) (bound : n ≤ 2) :
    bytes 3 (events m n) = text (contents n) ∧ bytes 2 (events m n) = [] := by
  have possibilities : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases possibilities with rfl | rfl | rfl <;> exact ⟨rfl,rfl⟩

run_cmd do
  checkNativeProofAxioms ``reportInserts
  checkNativeProofAxioms ``fieldTrace
  checkNativeProofAxioms ``reportTrace
  checkNativeProofAxioms ``reportOK
  checkNativeProofAxioms ``reportBytes

end NativeProof.LocalCReleaseIds
