import ClosureStorage

namespace NiuePay.ClosureStorage
open NiuePay.ConcreteRam
set_option autoImplicit false

abbrev Heap := Chain Byte

def view (xs : Heap) : Memory := fun a => load 0 a xs

theorem projects (xs : Heap) (a : Address) (v : Byte) :
    view (store 0 a v xs) = put (view xs) a v := by
  funext b
  exact loadStore 0 a b v xs

def run : Heap → List Access → Option Heap
  | xs, [] => some xs
  | xs, .read p v :: rest => if load 0 p xs = v then run xs rest else none
  | xs, .write p v :: rest => run (store 0 p v xs) rest

theorem refines (xs : Heap) (t : List Access) :
    (run xs t).map view = replay (view xs) t := by
  induction t generalizing xs with
  | nil => rfl
  | cons e t ih =>
    cases e with
    | read p v =>
      rw [run,replay]
      change _ = if load 0 p xs = v then _ else _
      split
      · exact ih _
      · rfl
    | write p v => rw [run,ih,replay,projects]

theorem preserves (xs ys : Heap) (t : List Access) (good : Unique xs)
    (ok : run xs t = some ys) : Unique ys := by
  induction t generalizing xs with
  | nil =>
    simp [run] at ok
    exact ok ▸ good
  | cons e t ih =>
    cases e with
    | read p v =>
      rw [run] at ok
      split at ok
      · exact ih _ good ok
      · contradiction
    | write p v => exact ih _ (uniqueStore 0 p v xs good) ok

theorem complete (xs : Heap) (t : List Access) (m : Memory) :
    (∃ ys, run xs t = some ys ∧ view ys = m) ↔ Checked (view xs) t m := by
  rw [← exactReplay,← refines]
  cases run xs t <;> simp

theorem sequence (xs : Heap) (left right : List Access) :
    run xs (left ++ right) = (run xs left).bind (fun ys => run ys right) := by
  induction left generalizing xs with
  | nil => rfl
  | cons e _ ih =>
    cases e with
    | read p v =>
      rw [List.cons_append,run,run]
      split
      · exact ih _
      · rfl
    | write p v => exact ih _

/-- Use arbitrary memories and arbitrary interleavings of the two loops.
    In particular a read may see data deposited by any earlier call. -/
theorem allSpans (xs : Heap) (good : Unique xs) (ops : List Span) :
    ∃ ys, run xs (blocks (view xs) ops).2 = some ys ∧
          view ys = (blocks (view xs) ops).1 ∧ Unique ys := by
  have ok := (exactReplay _ _ _).mp (blocksReplay (view xs) ops)
  obtain ⟨ys,steps,e⟩ := (complete _ _ _).mpr ok
  exact ⟨ys,steps,e,preserves _ _ _ good steps⟩

theorem loopRoundTrip (xs : Heap) (a : Address) (n x : Nat) (size : n ≤ 2^64) :
    ∃ ys, run xs (writeTrace a n x) = some ys ∧
      run ys (readTrace (view ys) a n) = some ys ∧
      (readLoop (view ys) a n 0).1 = x % 256^n := by
  have written := writeReplay (view xs) a n x
  rw [writeOrder] at written
  obtain ⟨ys,steps,e⟩ := (complete _ _ _).mpr ((exactReplay _ _ _).mp written)
  refine ⟨ys,steps,?_,?_⟩
  · suffices eq : ∀ t : List Access, (∀ ev ∈ t, ∃ p, ev = .read p (view ys p)) →
        run ys t = some ys by
      apply eq
      intro ev member
      unfold readTrace at member
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp member
      exact ⟨_,rfl⟩
    intro t
    induction t with
    | nil => intro; rfl
    | cons hd tl ih =>
      intro only
      obtain ⟨p,rfl⟩ := only hd (by simp)
      rw [run,if_pos (show load 0 p ys = view ys p from rfl)]
      exact ih (fun ev mem => only ev (List.mem_cons_of_mem _ mem))
  · rw [e,roundTrip _ a n x size]

#print axioms projects
#print axioms refines
#print axioms preserves
#print axioms complete
#print axioms sequence
#print axioms allSpans
#print axioms loopRoundTrip
end NiuePay.ClosureStorage
