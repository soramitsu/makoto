import DataRankedSequentialFill

/-! For a descending integer recurrence it suffices to bound a
    nonempty invariant on the negative tail. At and above zero the
    original expression may return values outside the invariant. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.Countdown
open FiniteChain (Args)
open Digits (arg)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem Position.read (k : Position) (xs : Args) (i : Int) :
    arg (k.put xs i) k.key = .int i := by cases k <;> rfl

theorem Position.write (k : Position) (xs : Args) (i j : Int) :
    k.put (k.put xs i) j = k.put xs j := by cases k <;> rfl

theorem Position.before (k : Position) (xs : Args) (i : Int) :
    k.next (k.put xs i) = k.put xs (i-1) := by rw [next,k.read,k.write,Image.numInt]

structure Invariant where
  key : Position
  apply : Args → Image → Image
  pool : Args → List Image
  seed : Args → Image
  start : ∀ xs, seed xs ∈ pool xs
  closed : ∀ xs, (arg xs key.key).num < 0 →
    ∀ y, y ∈ pool (key.next xs) → apply xs y ∈ pool xs

namespace Invariant
variable (r : Invariant)

open Classical in
noncomputable def step (xs : Args) (i : Int) (y : Image) : Image :=
  if i < 0 ∧ y ∉ r.pool (r.key.put xs (i-1)) then r.seed (r.key.put xs i)
  else r.apply (r.key.put xs i) y

theorem inside (xs : Args) {i : Int} (neg : i < 0) (y : Image) :
    r.step xs i y ∈ r.pool (r.key.put xs i) := by
  rw [step]
  split
  · exact r.start _
  · rename_i good
    apply r.closed
    · rw [r.key.read,Image.numInt]
      exact neg
    · rw [r.key.before]
      exact Classical.byContradiction fun bad => good ⟨neg,bad⟩

theorem finite (xs : Args) : FiniteChain.Range (r.step xs) := by
  intro i
  exact ⟨_,r.inside xs (i := .negSucc i) (by omega)⟩

noncomputable def track (xs : Args) : Int → Image :=
  FiniteChain.path (r.step xs) (r.finite xs) .unit

theorem stable (xs : Args) (i : Int) : r.track (r.key.put xs i) = r.track xs := by
  have eq : r.step (r.key.put xs i) = r.step xs := by
    funext j y
    simp only [step,r.key.write]
    split <;> rename_i guard <;> rw [r.key.write] at guard
    · rw [if_pos guard]
    · rw [if_neg guard]
  unfold track
  congr 1

theorem member (xs : Args) {i : Int} (neg : i < 0) :
    r.track xs i ∈ r.pool (r.key.put xs i) := by
  rw [track,FiniteChain.extendsPath]
  exact r.inside xs neg _

theorem path (xs : Args) (i : Int) :
    r.track xs i = r.apply (r.key.put xs i) (r.track xs (i-1)) := by
  have eq : r.track xs i = r.step xs i (r.track xs (i-1)) :=
    FiniteChain.extendsPath _ _ _ i
  rw [eq,step,if_neg]
  exact fun bad => bad.2 (r.member xs (by omega))

noncomputable def result (xs : Args) : Image :=
  r.apply xs (r.track xs ((arg xs r.key.key).num-1))

theorem canonical (xs : Args) (i : Int) :
    r.result (r.key.put xs i) = r.track xs i := by
  rw [result,r.stable,r.key.read,Image.numInt,r.path xs i]

theorem solves (xs : Args) : r.result xs = r.apply xs (r.result (r.key.next xs)) := by
  rw [Position.next,r.canonical]
  rfl

#print axioms finite
#print axioms path
#print axioms solves
end Invariant
end Makoto.S1.Raw.Full.Goal.Ranked.Countdown
