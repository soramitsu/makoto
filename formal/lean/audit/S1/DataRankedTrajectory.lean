import DataRankedCursor

/-! A finite recurrence need not stop at a fixed index. Choose the
    answer at minus one using arbitrary continuation length. Use it
    once to compute zero and continue forward. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.FiniteChain
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

variable {β : Type}

def Range (step : Int → β → β) : Prop :=
  FiniteRange fun i => step (.negSucc i)

variable (step : Int → β → β) (finite : Range step) (a : β)

noncomputable def start : Rule β where
  base := step 0 (backward finite a 0).val
  step := step
  finite := finite

noncomputable def path : Int → β
  | .ofNat n => forward (start step finite a) n
  | .negSucc k => (backward finite a k).val

theorem extendsPath (i : Int) : path step finite a i = step i (path step finite a (i-1)) := by
  cases i with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ k =>
      rw [show Int.ofNat (k+1) - 1 = Int.ofNat k by change ((k+1 : Nat) : Int) - 1 = k; omega]
      rfl
  | negSucc k => exact recurrence finite a k

structure Link where
  index : Args → Image
  put : Args → Int → Args
  apply : Args → Image → Image
  finite : ∀ xs, ∃ ys : List Image, ∀ y, apply xs y ∈ ys
  get : ∀ xs i, index (put xs i) = .int i
  set : ∀ xs i j, put (put xs i) j = put xs j

namespace Link
variable (c : Link)

noncomputable def track (xs : Args) : Int → Image :=
  path (fun i => c.apply (c.put xs i)) (fun _ => c.finite _) .unit

def body (f : Args → Image) (xs : Args) : Image :=
  c.apply xs (f (c.put xs ((c.index xs).num-1)))

noncomputable def result (xs : Args) : Image :=
  c.apply xs (c.track xs ((c.index xs).num-1))

theorem stable (xs : Args) (i : Int) : c.track (c.put xs i) = c.track xs := by
  have eq : (fun j => c.apply (c.put (c.put xs i) j)) =
      (fun j => c.apply (c.put xs j)) := by simp only [c.set]
  unfold track
  congr 1

theorem canonical (xs : Args) (i : Int) : c.result (c.put xs i) = c.track xs i := by
  rw [result,c.stable,c.get,Image.numInt]
  exact (extendsPath (fun j => c.apply (c.put xs j)) (fun _ => c.finite _) .unit i).symm

theorem solvesBody (xs : Args) : c.result xs = c.body c.result xs := by
  rw [body,c.canonical]
  rfl

#print axioms stable
#print axioms canonical
#print axioms solvesBody
end Link

#print axioms extendsPath
end Makoto.S1.Raw.Full.Goal.Ranked.FiniteChain
