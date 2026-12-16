/-!
Both C logs write printable fields separated by one space and finish
each row with LF. Decode bytes before any text newline normalization.
This layer is independent of tag-specific field counts and values.
-/
namespace NativeProof.LocalFrame

abbrev Field := List Nat
abbrev Row := List Field
abbrev Rows := List Row

def printable (b : Nat) : Bool := 33 ≤ b && b ≤ 126
def validField (f : Field) : Bool := !f.isEmpty && f.all printable
def validRow (r : Row) : Bool := !r.isEmpty && r.all validField
def valid (rs : Rows) : Bool := rs.all validRow

private def more : Row → List Nat
  | [] => [10]
  | f :: fs => 32 :: (f ++ more fs)

def line : Row → List Nat
  | [] => [10]
  | f :: fs => f ++ more fs

def render (rs : Rows) : List Nat := (rs.map line).flatten

-- Reading from the right, only an LF may start a new row. Retain empty
-- fields until validation so extra spaces and blank rows cannot disappear.
private def step (b : Nat) (rs : Rows) : Option Rows :=
  if b = 10 then some ([[]] :: rs) else
  match rs with
  | (f :: fs) :: rest =>
    if b = 32 then some (([] :: f :: fs) :: rest)
    else some (((b :: f) :: fs) :: rest)
  | _ => none

private def splitRows : List Nat → Option Rows
  | [] => some []
  | b :: bs => (splitRows bs).bind (step b)

def read (bs : List Nat) : Option Rows := (splitRows bs).filter valid

private theorem recover {bs : List Nat} {rs : Rows} (h : splitRows bs = some rs) :
    bs = render rs := by
  induction bs generalizing rs with
  | nil => simp [splitRows] at h; subst rs; rfl
  | cons b bs ih =>
    obtain ⟨xs, tail, one⟩ := Option.bind_eq_some_iff.mp h
    rw [ih tail]
    unfold step at one
    split at one
    · subst b; cases one; rfl
    · split at one
      · split at one
        · subst b; cases one; rfl
        · cases one; rfl
      · contradiction

private theorem field {bs f g : Field} {fs : Row} {rs : Rows}
    (plain : f.all printable = true) (tail : splitRows bs = some ((g :: fs) :: rs)) :
    splitRows (f ++ bs) = some (((f ++ g) :: fs) :: rs) := by
  induction f with
  | nil => exact tail
  | cons b f ih =>
    rw [List.all_cons, Bool.and_eq_true] at plain
    have lo : 33 ≤ b := of_decide_eq_true (Bool.and_eq_true_iff.mp plain.1).1
    simp [splitRows, ih plain.2, step, show b ≠ 10 by omega, show b ≠ 32 by omega]

private theorem row {bs : List Nat} {r : Row} {rs : Rows}
    (ok : validRow r = true) (tail : splitRows bs = some rs) :
    splitRows (line r ++ bs) = some (r :: rs) := by
  induction r with
  | nil => contradiction
  | cons f fs ih =>
    have good : validField f = true ∧ fs.all validField = true :=
      Bool.and_eq_true_iff.mp ((Bool.and_eq_true_iff.mp ok).2)
    have next : splitRows (more fs ++ bs) = some (([] :: fs) :: rs) := by
      cases fs with
      | nil => simp [more, splitRows, tail, step]
      | cons g gs =>
        have rest := ih (by simpa [validRow] using good.2)
        change splitRows (32 :: (line (g :: gs) ++ bs)) = _
        rw [splitRows, rest]
        rfl
    simpa [line] using field (Bool.and_eq_true_iff.mp good.1).2 next

private theorem complete {rs : Rows} (ok : valid rs = true) :
    splitRows (render rs) = some rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [valid, List.all_cons, Bool.and_eq_true] at ok
    exact row ok.1 (ih ok.2)

theorem read_iff {bs : List Nat} {rs : Rows} :
    read bs = some rs ↔ bs = render rs ∧ valid rs = true := by
  rw [read, Option.filter_eq_some_iff]
  constructor
  · exact fun ⟨h, ok⟩ => ⟨recover h, ok⟩
  · rintro ⟨rfl, ok⟩
    exact ⟨complete ok, ok⟩

theorem unique {xs ys : Rows} (hx : valid xs = true) (hy : valid ys = true)
    (same : render xs = render ys) : xs = ys :=
  Option.some.inj ((read_iff.mpr ⟨rfl, hx⟩).symm.trans (read_iff.mpr ⟨same, hy⟩))

theorem rowValid {rs : Rows} (ok : valid rs = true) {xs : Row} (mem : xs ∈ rs) :
    valid [xs] = true := by
  simpa [valid] using List.all_eq_true.mp ok xs mem

theorem lineBytes {xs : Row} (ok : valid [xs] = true) : ∀ b ∈ line xs, b < 256 := by
  induction xs with
  | nil => contradiction
  | cons f fs ih =>
    obtain ⟨first, rest⟩ : validField f = true ∧ fs.all validField = true := by
      simpa [valid, validRow] using ok
    intro b mem
    rw [line] at mem
    rcases List.mem_append.mp mem with h | h
    · have plain := List.all_eq_true.mp (Bool.and_eq_true_iff.mp first).2 b h
      have hi : b ≤ 126 := of_decide_eq_true (Bool.and_eq_true_iff.mp plain).2
      omega
    · cases fs with
      | nil => simp [more] at h; omega
      | cons g gs =>
        rw [more] at h
        rcases List.mem_cons.mp h with rfl | h
        · decide
        · exact ih (by simpa [valid, validRow] using rest) b h

theorem controls :
    read [65,32,48,10,66,10] = some [[[65],[48]],[[66]]] ∧
    read [65,32,32,48,10] = none ∧ read [65,32,10] = none ∧
    read [32,65,10] = none ∧ read [65,10,10] = none ∧
    read [65,13,10] = none ∧ read [65,11,66,10] = none ∧
    read [65,10,66] = none ∧ read [127,10] = none := by
  decide +kernel

run_cmd do
  checkNativeProofAxioms ``read_iff
  checkNativeProofAxioms ``unique
  checkNativeProofAxioms ``rowValid
  checkNativeProofAxioms ``lineBytes
  checkNativeProofAxioms ``controls

end NativeProof.LocalFrame
