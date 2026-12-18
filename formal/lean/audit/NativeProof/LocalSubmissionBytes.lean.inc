import LocalSubmissionCanonical

/-!
For any accepted operation sequence, concatenate the decoded payloads
for one file. Prove byte equality with that file in the joint execution,
including the case where several writes complete one line.
-/
namespace NativeProof.LocalSubmissionBytes
open LocalSubmissionLines (check encode get put start empty add tag Slots Line)
open LocalSubmissionRead (route width ending payload)
open LocalSubmissionCanonical (good canonical)
open LocalSubmissionWord (fields)
open LocalOutputBuffer (file)
open LocalOutputTrace (project)
open LocalWireBytes (pack unpack)

def submitted (d : Nat) (ns : List Nat) : List Nat :=
  ns.flatMap fun n => if tag n = d then (fields n).data else []

private abbrev channel (d : Nat) := d ∈ [65,80,82,84,76]

private theorem slot {d t : Nat} (hd : channel d) (ht : channel t) (s : Slots) (v : Line) :
    get (put s t v) d = if t = d then v else get s d := by
  simp only [channel, List.mem_cons, List.not_mem_nil, or_false] at hd ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem head {d t : Nat} (hd : channel d) (ht : channel t) (x : Nat) (js : List Nat) :
    LocalWire.bytes (file d (project ((t + 256 * x) :: js))) =
      (if t = d then unpack x else []) ++ LocalWire.bytes (file d (project js)) := by
  have small : t < 256 := by simp [channel] at ht; omega
  have low : (t + 256 * x) % 256 = t := by omega
  have high : (t + 256 * x) / 256 = x := by omega
  unfold project
  rw [List.foldr_cons]
  rw [low, high]
  simp only [channel, List.mem_cons, List.not_mem_nil, or_false] at hd ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;>
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem appended {n : Nat} (valid : good n = true) {s : Slots} {xs : List Nat}
    (pending : get s (tag n) = encode xs) :
    add s n = encode (xs ++ (fields n).data) := by
  obtain ⟨ok, word, _⟩ := canonical valid
  obtain ⟨_, w, _, p, _⟩ := LocalSubmissionWord.recover ok
  rw [word] at w p
  rw [add, pending, w, p, LocalSubmissionLines.join]

private theorem combine {d : Nat} (hd : channel d) {ns js xs : List Nat} {s : Slots}
    (valid : ns.all good = true) (seen : check ns s js = true)
    (pending : get s d = encode xs) (fit : ∀ b ∈ xs, b < 256) :
    LocalWire.bytes (file d (project js)) = xs ++ submitted d ns := by
  induction ns generalizing s js xs with
  | nil =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at seen
    obtain ⟨rfl, rfl⟩ := seen
    have init : get empty d = start := by unfold LocalSubmissionLines.get; split <;> rfl
    have h : pack xs = 1 := congrArg Line.word (pending.symm.trans init)
    have nil : xs = [] := by
      rw [← LocalWireBytes.recover fit, h, unpack, if_pos (by decide)]
    rw [nil]
    simp only [channel, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> rfl
  | cons n ns ih =>
    obtain ⟨first, rest⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨ok, _, other⟩ := canonical first
    rw [show submitted d (n :: ns) =
      (if tag n = d then (fields n).data else []) ++ submitted d ns from List.flatMap_cons]
    rw [check.eq_def] at seen
    dsimp only at seen
    split at seen
    · rename_i ht
      split at seen
      · split at seen
        · cases js with
          | nil => contradiction
          | cons j js =>
            obtain ⟨word, tail⟩ := Bool.and_eq_true_iff.mp seen
            rw [eq_of_beq word]
            by_cases eq : tag n = d
            · subst d
              have bytes : ∀ b ∈ xs ++ (fields n).data, b < 256 := by
                intro b mem
                exact (List.mem_append.mp mem).elim (fit b) (ok.bytes b)
              rw [appended first pending, show (encode (xs ++ (fields n).data)).word =
                  pack (xs ++ (fields n).data) from rfl, head hd ht, LocalWireBytes.recover bytes,
                  ih (xs := []) rest tail (by rw [slot hd ht, if_pos rfl]; rfl) (by simp)]
              simp
            · rw [head hd ht, if_neg eq, if_neg eq, List.nil_append, List.nil_append]
              exact ih rest tail (by rw [slot hd ht, if_neg eq]; exact pending) fit
        · by_cases eq : tag n = d
          · subst d
            rw [if_pos rfl, ← List.append_assoc]
            apply ih rest seen
            · rw [slot hd ht, if_pos rfl, appended first pending]
            · intro b mem
              exact (List.mem_append.mp mem).elim (fit b) (ok.bytes b)
          · rw [if_neg eq, List.nil_append]
            exact ih rest seen (by rw [slot hd ht, if_neg eq]; exact pending) fit
      · rw [other ‹route n % 4 ≠ 2›, ite_self, List.nil_append]
        exact ih rest (Bool.and_eq_true_iff.mp seen).2 pending fit
    · contradiction

theorem delivered {calls hooks js : List Nat} {f : LocalProcess.Files} {r : LocalProcess.Run}
    (seen : LocalSubmission.Verified calls hooks js f r)
    (valid : calls.all good = true) (d : Nat) (hd : d ∈ [65,80,82,84,76]) :
    submitted d hooks = LocalWire.bytes (file d f) := by
  have init : get empty d = encode [] := by unfold LocalSubmissionLines.get; split <;> rfl
  rw [seen.agreement, ← seen.result.delivered, combine hd valid seen.replay init (by simp)]
  rfl

run_cmd checkNativeProofAxioms ``delivered

end NativeProof.LocalSubmissionBytes
