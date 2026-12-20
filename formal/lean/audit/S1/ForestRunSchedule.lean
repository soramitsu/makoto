import ForestRunCode

/-! Enumerate only the allocations along the selected path. One oracle
answer is consumed for every attempt, regardless of success or failure.
The schedule and its array transformer do not inspect execution frames. -/
namespace Makoto.S1.Forest

abbrev Attempts := List (Nat × Call)

def Code.attempts (k : Nat) : Code → Attempts
  | .done => []
  | .call g more => (k,g) :: more.attempts k
  | .branch t y z more => (if k < t then y.attempts k else z.attempts k) ++ more.attempts k

def Code.countdown (c : Code) : Nat → Attempts
  | 0 => []
  | k+1 => c.attempts k ++ c.countdown k

def Shape.schedule (q : Shape) (i : Nat) :=
  match q.form with
  | .straight .. => q.code.attempts i
  | .loop .. | .recur .. => q.code.countdown i

def effect (oracle : Heap.Oracle) (x : Int) : Attempts → Nat → Roots → Roots
  | [],_,a => a
  | (k,g) :: more,cursor,a =>
    effect oracle x more (cursor+1) (if oracle cursor then g.changed k x a else a)

theorem effect_append (oracle : Heap.Oracle) (x : Int) (xs ys : Attempts) (cursor : Nat) (a : Roots) :
    effect oracle x (xs ++ ys) cursor a =
      effect oracle x ys (cursor+xs.length) (effect oracle x xs cursor a) := by
  induction xs generalizing cursor a with
  | nil => rfl
  | cons pair xs ih =>
    rcases pair with ⟨k,g⟩
    rw [List.cons_append,effect,ih,effect,List.length_cons]
    rw [show cursor+1+xs.length = cursor+(xs.length+1) by omega]

-- A statically untaken arm still owns its reserved slots. They must be
-- empty if a later iteration selects that arm on the same caller frame.
def Vacant (s : Frame) : Nat → Code → Prop
  | _,.done => True
  | dst,.call _ more => (s dst = none ∧ s (dst+1) = none) ∧ Vacant s (dst+14) more
  | dst,.branch _ y z more =>
    Vacant s (dst+1) y ∧ Vacant s (dst+1+y.slots) z ∧ Vacant s (dst+1+y.slots+z.slots) more

variable {s t : Frame} {dst : Nat} {c : Code}

theorem Vacant.of_empty (free : ∀ j, dst ≤ j → s j = none) : Vacant s dst c := by
  induction c generalizing dst with
  | done => trivial
  | call g more ih => exact ⟨⟨free _ (by omega),free _ (by omega)⟩,ih fun _ _ => free _ (by omega)⟩
  | branch _ y z more hy hz hm =>
    exact ⟨hy fun _ _ => free _ (by omega),hz fun _ _ => free _ (by omega),
      hm fun _ _ => free _ (by omega)⟩

theorem Vacant.keep (ok : Vacant s dst c)
    (stable : ∀ j, dst ≤ j → j < dst+c.slots → t j = s j) : Vacant t dst c := by
  induction c generalizing dst with
  | done => trivial
  | call g more ih =>
    rw [Code.slots] at stable
    rw [Vacant] at ok ⊢
    exact ⟨⟨(stable _ (by omega) (by omega)).trans ok.1.1,
      (stable _ (by omega) (by omega)).trans ok.1.2⟩,
      ih ok.2 (fun _ _ _ => stable _ (by omega) (by omega))⟩
  | branch _ y z more hy hz hm =>
    rw [Code.slots] at stable
    rw [Vacant] at ok ⊢
    exact ⟨hy ok.1 (fun _ _ _ => stable _ (by omega) (by omega)),
      hz ok.2.1 (fun _ _ _ => stable _ (by omega) (by omega)),
      hm ok.2.2 (fun _ _ _ => stable _ (by omega) (by omega))⟩

theorem Vacant.slot (ok : Vacant s dst c) (v : Value) {j : Nat} (low : j < dst) :
    Vacant (setSlot s j (some v)) dst c :=
  ok.keep fun _ _ _ => slot_frame _ _ (by omega)

end Makoto.S1.Forest
