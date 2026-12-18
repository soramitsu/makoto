import LocalCTest

/-!
Permute whole operand evaluations. The first of four or three operands
and the order of the final pair can be chosen independently at each
site. Short-circuit operators have a fixed left-to-right rule.
-/
namespace NativeProof.LocalCTest
open LocalCFrame (Visible Memory)

structure Permutation where
  first4 : Fin 4
  first3 : Fin 3
  reverse : Bool

abbrev Order := Nat → Permutation

variable {α β γ δ ε : Type} {v : Visible} {m : Memory}

def two (o : Permutation) (a : Read α) (b : Read β) (k : α → β → Read ε) :=
  if o.reverse then b.seq fun y => a.seq fun x => k x y
  else a.seq fun x => b.seq fun y => k x y

def three (o : Permutation) (a : Read α) (b : Read β) (c : Read γ)
    (k : α → β → γ → Read ε) :=
  match o.first3.val with
  | 0 => a.seq fun x => two o b c (k x)
  | 1 => b.seq fun y => two o a c (fun x => k x y)
  | _ => c.seq fun z => two o a b (fun x y => k x y z)

def four (o : Permutation) (a : Read α) (b : Read β) (c : Read γ) (d : Read δ)
    (k : α → β → γ → δ → Read ε) :=
  match o.first4.val with
  | 0 => a.seq fun x => three o b c d (k x)
  | 1 => b.seq fun y => three o a c d (fun x => k x y)
  | 2 => c.seq fun z => three o a b d (fun x y => k x y z)
  | _ => d.seq fun t => three o a b c (fun x y z => k x y z t)

theorem val_two (o : Permutation) (a : Read α) (b : Read β) (k : α → β → Read ε) :
    (two o a b k).val v m =
      (a.val v m).bind fun x => (b.val v m).bind fun y => (k x y).val v m := by
  unfold two
  split
  · cases ha : a.val v m <;> cases hb : b.val v m <;> simp [Read.val_seq, ha, hb]
  · simp only [Read.val_seq]

theorem val_three (o : Permutation) (a : Read α) (b : Read β) (c : Read γ)
    (k : α → β → γ → Read ε) :
    (three o a b c k).val v m =
      (a.val v m).bind fun x => (b.val v m).bind fun y =>
      (c.val v m).bind fun z => (k x y z).val v m := by
  unfold three
  split
  · simp only [Read.val_seq, val_two]
  · cases ha : a.val v m <;> cases hb : b.val v m <;> simp [Read.val_seq, val_two, ha, hb]
  · cases ha : a.val v m <;> cases hb : b.val v m <;> cases hc : c.val v m <;>
      simp [Read.val_seq, val_two, ha, hb, hc]

theorem val_four (o : Permutation) (a : Read α) (b : Read β) (c : Read γ) (d : Read δ)
    (k : α → β → γ → δ → Read ε) :
    (four o a b c d k).val v m =
      (a.val v m).bind fun x => (b.val v m).bind fun y =>
      (c.val v m).bind fun z => (d.val v m).bind fun t => (k x y z t).val v m := by
  unfold four
  split
  · simp only [Read.val_seq, val_three]
  · cases ha : a.val v m <;> cases hb : b.val v m <;> simp [Read.val_seq, val_three, ha, hb]
  · cases ha : a.val v m <;> cases hb : b.val v m <;> cases hc : c.val v m <;>
      simp [Read.val_seq, val_three, ha, hb, hc]
  · cases ha : a.val v m <;> cases hb : b.val v m <;> cases hc : c.val v m <;>
      cases hd : d.val v m <;> simp [Read.val_seq, val_three, ha, hb, hc, hd]

variable {a a' : Read α} {b b' : Read β} {c c' : Read γ} {d d' : Read δ}
  {A : α → α → Prop} {B : β → β → Prop} {C : γ → γ → Prop} {D : δ → δ → Prop}
  {E : ε → ε → Prop}

theorem Twin.two (o : Permutation) {k l : α → β → Read ε}
    (ha : Twin v a a' A) (hb : Twin v b b' B)
    (next : ∀ x x' y y', A x x' → B y y' → Twin v (k x y) (l x' y') E) :
    Twin v (LocalCTest.two o a b k) (LocalCTest.two o a' b' l) E := by
  unfold LocalCTest.two
  split
  · exact hb.seq fun _ _ h => ha.seq fun _ _ g => next _ _ _ _ g h
  · exact ha.seq fun _ _ g => hb.seq fun _ _ h => next _ _ _ _ g h

theorem Twin.three (o : Permutation) {k l : α → β → γ → Read ε}
    (ha : Twin v a a' A) (hb : Twin v b b' B) (hc : Twin v c c' C)
    (next : ∀ x x' y y' z z', A x x' → B y y' → C z z' → Twin v (k x y z) (l x' y' z') E) :
    Twin v (LocalCTest.three o a b c k) (LocalCTest.three o a' b' c' l) E := by
  unfold LocalCTest.three
  split
  · exact ha.seq fun _ _ g => Twin.two o hb hc fun _ _ _ _ h i => next _ _ _ _ _ _ g h i
  · exact hb.seq fun _ _ h => Twin.two o ha hc fun _ _ _ _ g i => next _ _ _ _ _ _ g h i
  · exact hc.seq fun _ _ i => Twin.two o ha hb fun _ _ _ _ g h => next _ _ _ _ _ _ g h i

theorem Twin.four (o : Permutation) {k l : α → β → γ → δ → Read ε}
    (ha : Twin v a a' A) (hb : Twin v b b' B) (hc : Twin v c c' C) (hd : Twin v d d' D)
    (next : ∀ x x' y y' z z' t t', A x x' → B y y' → C z z' → D t t' →
      Twin v (k x y z t) (l x' y' z' t') E) :
    Twin v (LocalCTest.four o a b c d k) (LocalCTest.four o a' b' c' d' l) E := by
  unfold LocalCTest.four
  split
  · exact ha.seq fun _ _ g => Twin.three o hb hc hd fun _ _ _ _ _ _ h i j =>
      next _ _ _ _ _ _ _ _ g h i j
  · exact hb.seq fun _ _ h => Twin.three o ha hc hd fun _ _ _ _ _ _ g i j =>
      next _ _ _ _ _ _ _ _ g h i j
  · exact hc.seq fun _ _ i => Twin.three o ha hb hd fun _ _ _ _ _ _ g h j =>
      next _ _ _ _ _ _ _ _ g h i j
  · exact hd.seq fun _ _ j => Twin.three o ha hb hc fun _ _ _ _ _ _ g h i =>
      next _ _ _ _ _ _ _ _ g h i j

-- Replacing any metadata argument by a constant in the original
-- tree leaves the other argument at its original evaluation point.
theorem three_dummy (o : Permutation) (r : Read α) :
    three o (.done 0) (.done 0) r (fun (_ _ : Nat) x => .done x) =
      r.seq Read.done := by
  unfold three two
  split <;> split <;> rfl

theorem four_dummy (o : Permutation) (r : Read α) :
    four o (.done 0) (.done 0) (.done 0) r (fun (_ _ _ : Nat) x => .done x) =
      r.seq Read.done := by
  unfold four three two
  split <;> split <;> split <;> rfl

theorem Read.seq_done (r : Read α) : r.seq Read.done = r := by
  induction r with
  | done | fail => rfl
  | load _ _ _ _ ih => simp only [Read.seq, ih]

run_cmd do
  checkNativeProofAxioms ``val_two
  checkNativeProofAxioms ``val_three
  checkNativeProofAxioms ``val_four
  checkNativeProofAxioms ``Twin.two
  checkNativeProofAxioms ``Twin.three
  checkNativeProofAxioms ``Twin.four
  checkNativeProofAxioms ``three_dummy
  checkNativeProofAxioms ``four_dummy
  checkNativeProofAxioms ``Read.seq_done

end NativeProof.LocalCTest
