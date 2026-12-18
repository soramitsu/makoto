import LocalStdioEffects

/-!
Expand the actual hook arguments one byte at a time. The incomplete
line in output_record is distinct from any pending bytes inside libc.
Account for both before the last flush and for every hook prefix.
-/
namespace NativeProof.LocalStdioJournal
open LocalOutputBuffer (Event observe allowed selected sent)
open LocalSubmissionLines (tag Slots check)
open LocalSubmissionWord (fields)
open LocalSubmissionCanonical (good canonical)
open LocalSubmissionBytes (submitted)
open LocalTransport (codes)
open LocalStdioEffects (play close)

def events (ns : List Nat) : List Event :=
  ns.flatMap fun n => (fields n).data.map fun b => (tag n, b)

private theorem one (d t : Nat) (bs : List Nat) :
    sent d (bs.map fun b => (t,b)) = if t = d then bs else [] := by
  induction bs with
  | nil => simp [sent]
  | cons b bs ih =>
    change (if t = d then [b] else []) ++ sent d (bs.map fun x => (t,x)) = _
    rw [ih]
    split <;> rfl

theorem sentBytes (d : Nat) (ns : List Nat) : sent d (events ns) = submitted d ns := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    have append (a b : List Event) : sent d (a ++ b) = sent d a ++ sent d b := by simp [sent]
    rw [events, List.flatMap_cons, append, one]
    exact congrArg (List.append _) ih

private theorem bound {ns js : List Nat} {s : Slots} (checked : check ns s js = true)
    {n : Nat} (mem : n ∈ ns) : tag n ∈ [65,80,82,84,76] := by
  induction ns generalizing s js with
  | nil => contradiction
  | cons k ns ih =>
    rw [check.eq_def] at checked
    dsimp only at checked
    split at checked
    · rename_i valid
      rcases List.mem_cons.mp mem with rfl | later
      · exact valid
      split at checked
      · split at checked
        · cases js with
          | nil => contradiction
          | cons j js => exact ih (Bool.and_eq_true_iff.mp checked).2 later
        · exact ih checked later
      · exact ih (Bool.and_eq_true_iff.mp checked).2 later
    · contradiction

theorem prefixes {calls hooks js pre post : List Nat} {f : LocalProcess.Files}
    {r : LocalProcess.Run} (seen : LocalSubmission.Verified calls hooks js f r)
    (valid : calls.all good = true) (splitAt : hooks = pre ++ post) (d : Nat) :
    let s := observe (events pre)
    selected d (codes s.journal) ++ s.pending d = submitted d pre := by
  have legal : ∀ e ∈ events pre, allowed e := by
    intro e member
    obtain ⟨n, hit, within⟩ := List.mem_flatMap.mp member
    obtain ⟨b, byte, rfl⟩ := List.mem_map.mp within
    have present : n ∈ calls := by rw [← seen.agreement, splitAt]; exact List.mem_append_left _ hit
    have small := (canonical (List.all_eq_true.mp valid n present)).1.bytes b byte
    have tags := bound seen.replay present
    simp at tags
    change tag n < 256 ∧ tag n ≠ 10 ∧ b < 256
    omega
  exact ((LocalOutputBuffer.prefixes legal).2 d).trans (sentBytes d pre)

theorem accounted {calls hooks js : List Nat} {f : LocalProcess.Files} {r : LocalProcess.Run}
    (seen : LocalSubmission.Verified calls hooks js f r) (valid : calls.all good = true)
    (d : Nat) (hd : d ∈ [65,80,82,84,76]) (policy : Nat → Nat) :
    let s := observe (events hooks)
    selected d (codes s.journal) ++ s.pending d = (close (play false policy d calls)).disk := by
  have bytes := LocalSubmissionBytes.delivered seen valid d hd
  have plain := (LocalStdioEffects.preserved seen valid d hd policy).1
  exact (prefixes seen valid (List.append_nil hooks).symm d).trans (bytes.trans plain.symm)

run_cmd do
  checkNativeProofAxioms ``sentBytes
  checkNativeProofAxioms ``prefixes
  checkNativeProofAxioms ``accounted

end NativeProof.LocalStdioJournal
