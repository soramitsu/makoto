import LocalCHashState
import LocalCLookupIO
import LocalCInterleave

/-!
The payload read is retained by lookup_read. Only its separate index
argument is an added memory operation. The hash suffix gets its slot
from a fresh probe after the assignment.
-/
namespace NativeProof.LocalCHash
open LocalCFrame (Memory Visible Byte Action Effect permit)
open LocalCEvaluation (Eval Inserts Policy Files Event Ready necessary)
open LocalCTest (word little)
open LocalCImages (Code Certified observe)
open LocalCGuardLog (Lookup marked send)
open LocalCTransferLog (Clock)
open LocalCLookupIO (site issue siteSafe issueSafe siteInserts issueInserts seqSafe seqInserts
  prefixEval prefixInserts)
open LocalCPrint (Allowed)
open LocalStdioForward (Piece)
open LocalCInterleave (legal ordered Values put)

variable {v : Visible} {p : Policy} {m u t : Memory} {f g : Files}
  {es : List Event} {a n x : Nat} {op : Action} {e : Effect}
  {s : Slots} {data i h : Nat} {b : Byte} {bs : List Byte} {c : Clock} {live : Bool}
  {raw obs : Code} {k l : Nat → Code}

def perform (v : Visible) (op : Action) (k : Effect → Code) : Code :=
  if permit v .program op then .access op k else .stop

def load (v : Visible) (a n : Nat) (k : Nat → Code) :=
  perform v (.load a n) fun e => k (little e.reads)

def readEvent (m : Memory) (a n : Nat) := Event.access (.load a n) (readEffect m a n)

theorem performInserts {k l : Effect → Code} (next : ∀ e, Inserts v (k e) (l e)) :
    Inserts v (perform v op k) (perform v op l) := by
  unfold perform
  split
  · exact .access (by assumption) next
  · exact .stop

theorem loadInserts (next : ∀ x, Inserts v (k x) (l x)) :
    Inserts v (load v a n k) (load v a n l) :=
  performInserts (fun _ => next _)

theorem storeEval {k : Effect → Code} (wrote : Stored v m a x op u e)
    (next : Eval p (k e) u f () t g es) :
    Eval p (perform v op k) m f () t g (.access op e :: es) := by
  rw [perform, if_pos wrote.allowed]
  apply Eval.access wrote.step
  rwa [wrote.memory]

theorem loadEval (live : word v m a n = some x) (next : Eval p (k x) m f () u g es) :
    Eval p (load v a n k) m f () u g (readEvent m a n :: es) := by
  obtain ⟨yes, got, same, val⟩ := wordLoad live
  rw [load, perform, if_pos yes]
  apply Eval.access got
  rwa [same, val]

theorem sampleEval (live : word v m a n = some x) (next : Eval p (k x) m f () u g es) :
    Eval p (observe a n k) m f () u g es := by
  obtain ⟨_, got, same, val⟩ := wordLoad live
  apply Eval.probe got
  rwa [same, val]

def parts (i a n : Nat) : List Piece :=
  [.text [32], .decimal i, .text [32], .decimal a, .text [32], .decimal n]

def suffix (h : Nat) : List Piece := [.text [32], .decimal h, .text [10]]

def report (c : Clock) (live : Bool) (i a n : Nat) :=
  LocalCLookupIO.seq (site c live 72) (issue (parts i a n))

def emitted (p : Policy) (f : Files) (c : Clock) (i a n : Nat) :=
  send p (marked p f c 72) 5 (parts i a n)

theorem reportInserts : Inserts v (.done ()) (report c live i a n) :=
  seqInserts siteInserts issueInserts

theorem reportSafe (v : Visible) (p : Policy) (m : Memory) (f : Files)
    (ok : Lookup c live) (ix : i < 8) (ptr : a < 2^64) (b : Byte) :
    Certified v p m f (report c live i a b.val) (emitted p f c i a b.val) := by
  apply seqSafe (siteSafe v p m f ok 72)
  apply issueSafe
  · simp [parts]
  · simp [parts, Allowed]; omega
  · change 63 < 4096
    decide

theorem suffixSafe (v : Visible) (p : Policy) (m : Memory) (f : Files) (bound : h < 4) :
    Certified v p m f (issue (suffix h)) (send p f 5 (suffix h)) := by
  apply issueSafe
  · simp [suffix]
  · simp [suffix, Allowed]; omega
  · change 22 < 4096
    decide

inductive Occ where
  | slot | ptr | ix | arg | byte
  deriving DecidableEq

def labels : List Occ := [.slot, .ptr, .ix, .arg, .byte]

def needs : Occ → List Occ
  | .byte => [.ptr, .ix, .arg]
  | _ => []

def address (s : Slots) (r : Values Occ) : Occ → Nat
  | .slot => s.slot
  | .ptr => s.key
  | .ix | .arg => s.index
  | .byte => r .ptr + r .ix

def width : Occ → Nat
  | .byte => 1
  | _ => 8

def fetch (v : Visible) (c : Clock) (live mode : Bool) (s : Slots)
    (r : Values Occ) (j : Occ) (k : Nat → Code) :=
  if j = .arg then
    if mode then observe s.index 8 k else k 0
  else
    load v (address s r j) (width j) fun x =>
      if j = .byte ∧ mode = true then
        LocalCLookupIO.seq (report c live (r .arg) (address s r j) x) (k x)
      else k x

def reads (v : Visible) (c : Clock) (live mode : Bool) (s : Slots) (k : Nat → Code) :
    List Occ → Values Occ → Code
  | [], r => k ((3*r .slot + r .byte) % 4)
  | j::js, r => fetch v c live mode s r j fun n => reads v c live mode s k js (put r j n)

def body (v : Visible) (c : Clock) (live mode : Bool) (s : Slots) (xs : List Occ)
    (k : Nat → Code) := reads v c live mode s k xs (fun _ => 0)

theorem bodyInserts {xs : List Occ} (next : ∀ x, Inserts v (k x) (l x)) :
    Inserts v (body v c live false s xs k) (body v c live true s xs l) := by
  have aux : ∀ js r w, (∀ j, j ≠ Occ.arg → r j = w j) →
      Inserts v (reads v c live false s k js r) (reads v c live true s l js w) := by
    intro js
    induction js with
    | nil =>
      intro r w same
      rw [reads, reads, same .slot (by decide), same .byte (by decide)]
      exact next _
    | cons j js ih =>
      intro r w same
      rw [reads, reads]
      by_cases arg : j = .arg
      · subst j
        simp only [fetch, if_true, Bool.false_eq_true, if_false]
        apply Inserts.probe rfl
        intro e
        apply ih
        intro j hj
        simp only [put, if_neg hj, same j hj]
      · have equal : address s r j = address s w j := by
          cases j <;> simp [address, same .ptr (by decide), same .ix (by decide)]
        simp only [fetch, if_neg arg, equal, Bool.false_eq_true, and_false, if_false, and_true]
        apply loadInserts
        intro x
        have tail := ih (put r j x) (put w j x) (by
          intro a ha
          simp only [put, same a ha])
        split
        · exact prefixInserts reportInserts tail
        · exact tail
  exact aux xs _ _ (fun _ _ => rfl)

run_cmd do
  checkNativeProofAxioms ``performInserts
  checkNativeProofAxioms ``loadInserts
  checkNativeProofAxioms ``storeEval
  checkNativeProofAxioms ``loadEval
  checkNativeProofAxioms ``sampleEval
  checkNativeProofAxioms ``reportInserts
  checkNativeProofAxioms ``reportSafe
  checkNativeProofAxioms ``suffixSafe
  checkNativeProofAxioms ``bodyInserts

end NativeProof.LocalCHash
