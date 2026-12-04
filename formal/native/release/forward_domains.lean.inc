import Lean

structure Range where
  base : Nat
  size : Nat

def finish (r : Range) := r.base + r.size
def nonwrap (r : Range) : Prop := finish r < 2^64 ∧ (0 < r.size → 0 < r.base)
def apart (r s : Range) : Prop :=
  r.size = 0 ∨ s.size = 0 ∨ finish r ≤ s.base ∨ finish s ≤ r.base

def inRange (r outer : Range) : Prop := outer.base ≤ r.base ∧ finish r ≤ finish outer

theorem apartSub (outer other r : Range) (inside : inRange r outer) (disjoint : apart outer other) :
    apart r other := by
  unfold inRange finish at inside
  unfold apart finish at *
  omega

-- A compiler-provided descriptor slot lies in the caller's private frame.
-- The callee can read its 16 bytes independently of either forwarded data loan.
theorem privateDescriptor (sp depth offset : Nat) (out src : Range)
    (stack : depth < sp ∧ sp < 2^64 ∧ sp % 16 = 0)
    (layout : depth % 16 = 0 ∧ offset % 8 = 0 ∧ offset + 16 ≤ depth)
    (exclusive : apart ⟨sp-depth,depth⟩ out ∧ apart ⟨sp-depth,depth⟩ src) :
    let desc : Range := ⟨sp-depth+offset,16⟩
    nonwrap desc ∧ desc.base % 8 = 0 ∧ apart desc out ∧ apart desc src := by
  dsimp
  have inside : inRange ⟨sp-depth+offset,16⟩ ⟨sp-depth,depth⟩ := by
    simp only [inRange, finish]
    omega
  refine ⟨?_, ?_, apartSub _ _ _ inside exclusive.1, apartSub _ _ _ inside exclusive.2⟩
  · simp only [nonwrap, finish]
    omega
  · omega

-- get/put_span accept a raw usize, including an index beyond the buffer.
-- Tagged calls increment their cursor only after testing it against capacity.
theorem cursor (tagged : Bool) (pos : Nat) (out : Range)
    (input : pos < 2^64 ∧ nonwrap out) (guard : tagged = true → pos < out.size) :
    (if tagged then (pos+1)%2^64 else pos) = (if tagged then pos+1 else pos) ∧
    (tagged = true → pos+1 ≤ out.size ∧ pos+1 < 2^64) := by
  cases tagged with
  | false => simp
  | true =>
    specialize guard rfl
    have h := input.2.1
    unfold finish at h
    have hw : pos+1 < 2^64 := by omega
    simp [Nat.mod_eq_of_lt hw]
    omega

theorem fullRead (src : Range) (valid : nonwrap src) :
    0 ≤ src.size ∧ finish src < 2^64 ∧ (∀ j, j < src.size → src.base+j < finish src) := by
  unfold nonwrap finish at *
  exact ⟨Nat.zero_le _, valid.1, fun j hj => by omega⟩
