import LoanControlLayout
import LoanControlDerive

namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
variable {l : Layout} {s : Frame} {q : Frame → Prop} {post : Goal} {i j : Nat}

theorem no_overflow (maximal : s j = some (.num .u16 65535)) :
    ¬ atom l (.increment i j) q s := by
  rintro ⟨n,read,_,_,hi,_⟩
  simp [maximal,Value.num] at read
  omega

theorem no_underflow (zero : s 2 = some (.num .u8 0)) :
    ¬ atom l .step q s := by
  rintro ⟨n,read,_,lo,_⟩
  simp [zero,Value.num] at read
  omega

theorem initialized (absent : s j = none) : ¬ atom l (.copy i j) q s := by
  rintro ⟨a,read,_⟩
  simp [absent] at read

theorem has_loan (absent : s 1 = none) : ¬ atom l .dispatch q s := by
  rintro ⟨a,b,c,d,⟨_,read⟩,_⟩
  simp [absent] at read

theorem protected_inputs (small : i ≤ 1) : ¬ atom l (.copy i j) q s := by
  rintro ⟨_,_,_,⟨unsafeIndex,_⟩,_⟩
  omega

theorem declared_slot (missing : l.slots[i]? = none) : ¬ atom l (.zero16 i) q s := by
  rintro ⟨⟨_,_,placed,_⟩,_⟩
  simp [missing] at placed

theorem wrong_width : ¬ atom locals (.zero16 2) q s := by
  rintro ⟨⟨_,ty,placed,fit⟩,_⟩
  have eq : Schema.Ty.Int .U8 = ty := Option.some.inj placed
  subst ty
  cases fit.1

theorem invalid_guard {a b : Code} (h : s j = some (.num .u8 1)) :
    ¬ vc l (.branch j a b) post s := by
  rintro ⟨_,⟨_,read⟩,_⟩
  simp [h,Value.num] at read

theorem no_uninitialized_return (absent : s j = none) : ¬ vc l (.stop (some j)) post s := by
  rintro ⟨_,read,_⟩
  simp [absent] at read

theorem no_escaping_jump {b : Bool} {q : Option Value → Frame → Prop} :
    ¬ vc l (.jump b j) (returns q) s := by
  intro h
  exact h

/-- Even a permissive postcondition cannot justify a back edge to an
unchanged state with a true guard. -/
theorem no_spin (h : s j = some (.scalar (.flag true))) :
    ¬ vc l (.loop [] j (.jump false 0)) post s := by
  rintro ⟨inv,⟨k,live⟩,step⟩
  induction k using Nat.strongRecOn with
  | ind k ih =>
    obtain ⟨b,⟨_,read⟩,edge⟩ := step k s live
    simp [h] at read
    subst b
    simp only [if_true] at edge
    obtain ⟨r,lt,next⟩ := edge
    exact ih r lt next

#print axioms no_overflow
#print axioms wrong_width
#print axioms no_spin
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured
