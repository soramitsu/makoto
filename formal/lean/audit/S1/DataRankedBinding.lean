import DataRankedMeasure

/-! Remember local bindings whose value is strictly smaller than
    the selected parameter. Shadowing replaces the old fact even
    when no bound can be established for the new value. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

structure Facts where
  armed : Bool
  small : Nat → Bool

def Facts.start (armed : Bool) : Facts := ⟨armed,fun _ => false⟩

def marked (key : Nat) (small : Nat → Bool) : Spec → Bool
  | ⟨.Bound i,_,_⟩ => small i
  | ⟨.SeqSubrange ⟨.Local x,_,_⟩ _ ⟨.Bound i,_,_⟩,_,_⟩ => x == key && small i
  | _ => false

def lowers (key : Nat) (small : Nat → Bool) (e : Spec) : Bool :=
  decrement key e || marked key small e

def Facts.bind (a : Facts) (key id : Nat) (e : Spec) : Facts :=
  ⟨a.armed,fun j => if j = id then a.armed && lowers key a.small e else a.small j⟩

def Limits (v : View) (key : Nat) (small : Nat → Bool) : Prop :=
  ∀ i, small i = true → size (v.bound i) < size (v.cur key)

variable {p : Program} {M : Meaning} {v : View} {key : Nat} {small : Nat → Bool} {e : Spec}

theorem markedSmaller (ok : marked key small e = true) (limits : Limits v key small) :
    size (@mean M p v e) < size (v.cur key) := by
  unfold marked at ok
  split at ok <;> try contradiction
  · exact limits _ ok
  · rename_i x _ _ a i _ _ _ _
    obtain ⟨same,short⟩ := Bool.and_eq_true_iff.mp ok
    have le : (v.bound i).num.toNat ≤ size (v.bound i) := Nat.le_max_left _ _
    have lt := limits i short
    have len : ∀ xs, size (.node .list xs) = xs.length := fun xs => by simp [size,Image.num]
    simp only [mean,len,slice,List.length_take,List.length_drop]
    omega

theorem lowered (ok : lowers key small e = true) (pos : 0 < size (v.cur key))
    (limits : Limits v key small) : size (@mean M p v e) < size (v.cur key) :=
  (Bool.or_eq_true_iff.mp ok).elim (fun h => decreases h pos) (fun h => markedSmaller h limits)

theorem extendLimits {a : Facts} (pos : a.armed → 0 < size (v.cur key))
    (limits : Limits v key a.small) (id : Nat) (e : Spec) :
    Limits (v.bind id (@mean M p v e)) key (a.bind key id e).small := by
  intro j hit
  simp only [Facts.bind] at hit
  simp only [View.bind]
  split at hit
  · rename_i eq
    rw [if_pos eq]
    obtain ⟨armed,low⟩ := Bool.and_eq_true_iff.mp hit
    exact lowered low (pos armed) limits
  · rename_i ne
    rw [if_neg ne]
    exact limits j hit

#print axioms markedSmaller
#print axioms lowered
#print axioms extendLimits
end Makoto.S1.Raw.Full.Goal.Ranked
