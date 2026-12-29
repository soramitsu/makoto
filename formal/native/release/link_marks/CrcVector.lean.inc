import CrcCopySlotModel
namespace CrcVector
open Norito.Release.CrcSlot
set_option maxHeartbeats 2000000
set_option maxRecDepth 32768
set_option linter.unusedSimpArgs false
def inv (p : Nat) (n : Int) (s : St) : Prop :=
  0 ≤ s.used ∧ s.used+s.left=n ∧ match p with
@0@  | _ => False
def body : Nat → Option (Nat × List Op)
@1@  | _ => none
def law (p end_ : Nat) (ops : List Op) := ∀ (n : Int) (s : St) (h : Nat → Int),
  inv p n s → safe n s h ops ∧ inv (next end_ s h ops) n (advance s h ops)
@2@theorem laws {p e ops} (hit : body p = some (e,ops)) : law p e ops := by
  have known : @3@ := by unfold body at hit; split at hit <;> simp_all
  rcases known with @4@
@5@inductive Run (n : Int) : Nat → St → Prop where
  | entry (d r t f : Int) (positive : 0 ≤ d ∧ 0 ≤ r ∧ r ≤ limit) (length : d+r=n) : Run n @6@ ⟨d,r,t,f⟩
  | step (prior : Run n p s) (atBlock : body p = some (e,ops)) (h : Nat → Int) :
    Run n (next e s h ops) (advance s h ops)
theorem invariant {n p s} (run : Run n p s) : inv p n s := by
  induction run with
  | entry d r t f positive length => exact ⟨positive.1,length,positive.2⟩
  | step prior hit h ih => exact (laws hit _ _ _ ih).2
theorem residual {n s} (run : Run n @7@ s) : 0 ≤ s.left ∧ s.left < 16 ∧ s.used+s.left=n := by
  have valid := invariant run; simp [inv] at valid; omega
theorem savedBytes {p n s e ops} (run : Run n p s) (hit : body p = some (e,ops))
    (h : Nat → Int) {pc off width} (member : (pc,off,width) ∈ events s h ops)
    {base top : Int} {a b : Int → α} (loan : base+n ≤ top-8 ∨ top ≤ base)
    (effect : Norito.Release.LinkSlotMemory.writesWithin a b (base+off) (base+off+width)) :
    Norito.Release.LinkSlotMemory.savedBytes a b top :=
  savedAt ((laws hit _ _ _ (invariant run)).1) member loan effect
#print axioms invariant
#print axioms savedBytes
#print axioms residual
end CrcVector
