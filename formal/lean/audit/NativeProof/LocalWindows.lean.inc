import LocalTimeline

/-!
Keep each bounds or capacity decision between its trigger and the
operations it authorizes, including transfers of zero bytes. The
release rule here is for the 35 calls. Final bucket cleanup has no
corresponding vector tests.
-/
namespace NativeProof.LocalWindows
open LocalTimeline (Mark Line direct guardAt move writeAt freeAt)

def replaceOps (t : Nat) : Line :=
  [(t,.sample 9), (t,.sample 10), move t 5, (t,.sample 11), (t,.sample 12), move t 2]

def eraseOps (t : Nat) : Line :=
  [move t 3, (t,.sample 25), move t 4, writeAt t 3]

def accept (prev : Option Mark) (m : Mark) (tail : Line) : Bool :=
  let t := m.1
  match m.2 with
  | .test 28 a b bit =>
    decide (prev = some (guardAt t 4 false) ∧ a < b ∧ bit = 0 ∧
      tail.take 2 = [move t 1, writeAt t 2])
  | .test 31 a b bit =>
    decide (prev = some (guardAt t 2 true) ∧ a < b ∧ bit = 1 ∧ tail.take 6 = replaceOps t)
  | .test 32 a b bit =>
    decide (prev = some (guardAt t 3 true) ∧ a < b ∧ bit = 0 ∧ tail.take 4 = eraseOps t)
  | .test 41 a b bit =>
    decide (prev = some (t,.sample 41) ∧ b = 0 ∧
      ((a = 0 ∧ bit = 0 ∧ tail.head? ≠ some (freeAt t 1)) ∨
       (0 < a ∧ bit = 1 ∧ tail.head? = some (freeAt t 1))))
  | .test .. => false
  | .outer tag 1 =>
    if tag = 'F'.toNat then
      match prev with
      | some (u,.test 41 a 0 1) => decide (t = u ∧ 0 < a)
      | _ => false
    else true
  | _ => true

def walk (prev : Option Mark) : Line → Bool
  | [] => true
  | m::ms => accept prev m ms && walk (some m) ms

theorem checked : direct.all (walk none) = true := by decide +kernel

-- The predecessor of the distinguished marker is the last element
-- of the prefix, including when the prefix is empty.
theorem focus {front rest : Line} {m : Mark} {prev : Option Mark}
    (ok : walk prev (front ++ m :: rest) = true) :
    accept (front.getLast?.or prev) m rest = true := by
  induction front generalizing prev with
  | nil =>
    rw [List.nil_append, walk, Bool.and_eq_true] at ok
    exact ok.1
  | cons x xs ih =>
    rw [List.cons_append, walk, Bool.and_eq_true] at ok
    have step := ih ok.2
    cases xs with
    | nil => exact step
    | cons y ys =>
      simp [List.getLast?_cons] at step ⊢
      exact step

variable {front rest : Line} {t a b bit : Nat}

theorem reached {m : Mark} (active : front ++ m :: rest ∈ direct) :
    accept front.getLast? m rest = true := by
  have h := focus (List.all_eq_true.mp checked _ active)
  simpa using h

theorem append (active : front ++ (t,.test 28 a b bit) :: rest ∈ direct) :
    front.getLast? = some (guardAt t 4 false) ∧ a < b ∧ bit = 0 ∧
    rest.take 2 = [move t 1, writeAt t 2] := of_decide_eq_true (reached active)

theorem replace (active : front ++ (t,.test 31 a b bit) :: rest ∈ direct) :
    front.getLast? = some (guardAt t 2 true) ∧ a < b ∧ bit = 1 ∧
    rest.take 6 = replaceOps t := of_decide_eq_true (reached active)

theorem erase (active : front ++ (t,.test 32 a b bit) :: rest ∈ direct) :
    front.getLast? = some (guardAt t 3 true) ∧ a < b ∧ bit = 0 ∧
    rest.take 4 = eraseOps t := of_decide_eq_true (reached active)

theorem vector (active : front ++ (t,.test 41 a b bit) :: rest ∈ direct) :
    front.getLast? = some (t,.sample 41) ∧ b = 0 ∧
      ((a = 0 ∧ bit = 0 ∧ rest.head? ≠ some (freeAt t 1)) ∨
       (0 < a ∧ bit = 1 ∧ rest.head? = some (freeAt t 1))) :=
  of_decide_eq_true (reached active)

theorem release (active : front ++ freeAt t 1 :: rest ∈ direct) :
    ∃ n, 0 < n ∧ front.getLast? = some (t,.test 41 n 0 1) := by
  have h := reached active
  simp only [freeAt, accept, ite_true] at h
  split at h
  next u n prev =>
    obtain ⟨rfl,pos⟩ := of_decide_eq_true h
    exact ⟨_, pos, prev⟩
  next => contradiction

theorem controls :
    walk none [guardAt 2 4 false, (2,.test 28 3 4 0), move 2 1, writeAt 2 2] = true ∧
    walk none [guardAt 2 4 false, move 2 1, (2,.test 28 3 4 0), writeAt 2 2] = false ∧
    walk none [(2,.sample 41), (2,.test 41 1 0 1), freeAt 3 1] = false ∧
    walk none [(2,.sample 41), (2,.test 41 0 0 0), freeAt 2 1] = false ∧
    walk none [freeAt 0 1] = false := by decide +kernel

run_cmd do
  checkNativeProofAxioms ``checked
  checkNativeProofAxioms ``focus
  checkNativeProofAxioms ``reached
  checkNativeProofAxioms ``append
  checkNativeProofAxioms ``replace
  checkNativeProofAxioms ``erase
  checkNativeProofAxioms ``vector
  checkNativeProofAxioms ``release
  checkNativeProofAxioms ``controls

end NativeProof.LocalWindows
