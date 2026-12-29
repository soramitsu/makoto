import FrameHeapPaths

/-! Count each shared slot once, including slots in suspended calls,
    saved snapshots and previously acquired arguments. A count of one
    suffices for an in-place update of the holder. All higher counts
    require detaching. -/

namespace NativeProof.Frames.Storage.Memory
open CoreExec RuntimeFrame RuntimeTrace RuntimeEntry TypeErasure
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

def Slot.address : Slot → Option Nat
  | .shared a => some a
  | _ => none

def activeAddresses (s : File) : List (Option Nat) := s.toList.map Slot.address

def waiting (r : Roots) : List (Option Nat) := r.stack.flatMap fun f => activeAddresses f.slots

def owners (r : Roots) (s : File) (a : Nat) : Nat :=
  r.saved.count a + (waiting r).count (some a) + (activeAddresses s).count (some a)

variable {r : Roots} {s : File} {a b i : Nat} {h h' : Heap} {v : Value} {x y : Slot}

theorem localMember : some a ∈ activeAddresses s ↔ ∃ i : Nat, s[i]? = some (Slot.shared a) := by
  constructor
  · intro yes
    obtain ⟨x,slot,addr⟩ := List.mem_map.mp yes
    have hit : x ∈ s := by simpa using slot
    have eq : x = .shared a := by cases x <;> simp [Slot.address] at addr ⊢; exact addr
    subst x
    exact Array.mem_iff_getElem?.mp hit
  · rintro ⟨_,hit⟩
    exact List.mem_map.mpr ⟨_,by simpa using Array.mem_of_getElem? hit,rfl⟩

theorem protectedMember : some a ∈ waiting r ↔
    ∃ f ∈ r.stack, ∃ j : Nat, f.slots[j]? = some (Slot.shared a) := by
  simp only [waiting,List.mem_flatMap,localMember]

theorem empty : owners r s a = 0 ↔
    ¬ r.holds a ∧ ∀ j : Nat, s[j]? ≠ some (Slot.shared a) := by
  simp only [owners,Nat.add_eq_zero_iff,List.count_eq_zero,localMember,protectedMember,
    Roots.holds,not_or,not_exists]

theorem excluding : Free r s i a ↔ owners r (s.setIfInBounds i .uninit) a = 0 := by
  rw [empty,Free]
  refine and_congr_right fun _ => ?_
  constructor
  · intro safe j
    by_cases eq : i = j
    · subst j
      rw [Array.getElem?_setIfInBounds]
      split <;> simp_all
    simpa [Array.getElem?_setIfInBounds,eq] using safe j (Ne.symm eq)
  · intro safe j other
    simpa [Array.getElem?_setIfInBounds,Ne.symm other] using safe j

theorem delta (hit : s[i]? = some x) (r : Roots) (y : Slot) (a : Nat) :
    owners r (s.setIfInBounds i y) a + (if x.address = some a then 1 else 0) =
    owners r s a + (if y.address = some a then 1 else 0) := by
  obtain ⟨fit,eq⟩ := Array.getElem?_eq_some_iff.mp hit
  have enough : i < (activeAddresses s).length := by simp [activeAddresses,fit]
  have entry : (activeAddresses s)[i] = x.address := by simp [activeAddresses,eq]
  have positive (yes : x.address = some a) : 0 < (activeAddresses s).count (some a) := by
    apply List.count_pos_iff.mpr
    rw [← yes,← entry]
    exact List.getElem_mem enough
  have changed : activeAddresses (s.setIfInBounds i y) = (activeAddresses s).set i y.address := by
    simp [activeAddresses]
  simp only [owners,changed,List.count_set enough,entry,beq_iff_eq]
  by_cases yes : x.address = some a
  · have := positive yes
    simp only [if_pos yes]
    omega
  simp [yes,Nat.add_assoc]

theorem sole (hit : s[i]? = some (Slot.shared a)) :
    Free r s i a ↔ owners r s a = 1 := by
  have count := delta hit r .uninit a
  simp [Slot.address] at count
  rw [excluding,← count]
  omega

theorem vacantAddress (hit : s[i]? = some x) (other : x.address ≠ some a) :
    Free r s i a ↔ owners r s a = 0 := by
  have count := delta hit r .uninit a
  rw [if_neg other] at count
  simp [Slot.address] at count
  rw [excluding,count]

theorem copyOnWrite (hit : s[i]? = some (Slot.shared a)) :
    Modify r s i h v (.shared a) h' (.shared b) ↔
    h' = h.put b v ∧ ((b = a ∧ owners r s a = 1) ∨ (b ≠ a ∧ owners r s b = 0)) := by
  constructor
  · intro made
    cases made with
    | arc _ free =>
      refine ⟨rfl,?_⟩
      by_cases same : b = a
      · subst b
        exact Or.inl ⟨rfl,(sole hit).mp free⟩
      exact Or.inr ⟨same,(vacantAddress hit (by simp [Slot.address,Ne.symm same])).mp free⟩
  · rintro ⟨rfl,(⟨rfl,one⟩|⟨neq,unused⟩)⟩
    · exact .arc _ ((sole hit).mpr one)
    exact .arc _ ((vacantAddress hit (by simp [Slot.address,Ne.symm neq])).mpr unused)

def reference (a : Nat) (x : Slot) : Nat := if x.address = some a then 1 else 0

theorem saved (r : Roots) (s : File) (a : Nat) (x : Slot) :
    owners (r.save x) s a = owners r s a + reference a x := by
  cases x <;> simp [owners,Roots.save,waiting,reference,Slot.address,List.count_cons] <;> omega

theorem transferred (hit : s[i]? = some x) (r : Roots) (a : Nat) :
    owners (r.save x) (s.setIfInBounds i .uninit) a = owners r s a := by
  rw [saved,reference,delta hit r]
  simp [Slot.address]

theorem cloned (hit : s[i]? = some (Slot.shared a)) (r : Roots) :
    owners (r.save (.shared a)) (s.setIfInBounds i (.shared a)) a = owners r s a + 1 := by
  have count := delta hit r (.shared a) a
  rw [saved]
  simp [reference,Slot.address] at count ⊢
  exact count

theorem promoted {xs : List Nat} (hit : s[i]? = some (.val (.words xs)))
    (ok : Loan r s i h (.val (.words xs)) h' (.shared a)) :
    owners r s a = 0 ∧
    owners (r.save (.shared a)) (s.setIfInBounds i (.shared a)) a = 2 := by
  cases ok with
  | promote _ free =>
    have before := (vacantAddress hit (by simp [Slot.address])).mp free
    have count := delta hit r (.shared a) a
    simp [before,Slot.address] at count
    exact ⟨before,by simp [saved,reference,Slot.address,count]⟩

theorem detached (hit : s[i]? = some (Slot.shared a))
    (held : 1 < owners r s a)
    (ok : Modify r s i h v (.shared a) h' (.shared b)) :
    b ≠ a ∧ owners r s b = 0 ∧ owners r (s.setIfInBounds i (.shared b)) b = 1 ∧
      owners r (s.setIfInBounds i (.shared b)) a + 1 = owners r s a := by
  obtain ⟨_,choice⟩ := (copyOnWrite hit).mp ok
  rcases choice with ⟨_,one⟩ | ⟨different,before⟩
  · omega
  refine ⟨different,before,?_,?_⟩
  · simpa [Slot.address,before,Ne.symm different] using delta hit r (.shared b) b
  simpa [Slot.address,different] using delta hit r (.shared b) a

run_cmd do
  checkNativeProofAxioms ``delta
  checkNativeProofAxioms ``sole
  checkNativeProofAxioms ``copyOnWrite
  checkNativeProofAxioms ``transferred
  checkNativeProofAxioms ``cloned
  checkNativeProofAxioms ``promoted
  checkNativeProofAxioms ``detached

end NativeProof.Frames.Storage.Memory
