import DropMemory

/-!
Undo transfers the old link to the store and detaches the head before
dropping its fields. This proof covers the eight-byte zero store on the
owned node. The remaining chain stays linked in exactly the same image
outside those eight bytes.
-/
namespace NativeProof.DetachedChain
open DropMemory

def clear (mem : Memory) (p : Nat) : Memory :=
  fun a => if p + 56 ≤ a ∧ a < p + 64 then some 0 else mem a

theorem outside (mem : Memory) (p a : Nat) (h : a < p + 56 ∨ p + 64 ≤ a) :
    clear mem p a = mem a := by
  unfold clear
  apply if_neg
  intro inside
  exact h.elim (fun lo => Nat.not_lt_of_ge inside.1 lo) (fun hi => Nat.not_lt_of_ge hi inside.2)

theorem loadCongr {m m' : Memory} {a w : Nat}
    (agree : ∀ i < w, m' (a + i) = m (a + i)) : load m' a w = load m a w := by
  induction w generalizing a with
  | zero => rfl
  | succ w ih =>
    have low : m' a = m a := agree 0 (by omega)
    have high : load m' (a + 1) w = load m (a + 1) w := by
      apply ih
      intro i hi
      rw [Nat.add_assoc]
      exact agree _ (by omega)
    simp only [load, low, high]

theorem cleared (mem : Memory) (p : Nat) : load (clear mem p) (p + 56) 8 = some 0 := by
  have zeros : load (clear mem p) (p + 56) 8 = load (fun _ => some 0) (p + 56) 8 := by
    apply loadCongr
    intro i hi
    have within : p + 56 ≤ p + 56 + i ∧ p + 56 + i < p + 64 :=
      ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hi (p + 56)⟩
    exact if_pos within
  exact zeros.trans rfl

variable {mem : Memory} {n : Node} {ns : List Node} {frame : List Block}

-- All fields read by the destructor except the link end at or before 56.
private theorem retarget {m m' : Memory} {old next : Nat} (f : Fields m n old)
    (agree : ∀ i < 56, m' (n.ptr + i) = m (n.ptr + i))
    (link : load m' (n.ptr + 56) 8 = some next) : Fields m' n next := by
  have eq : ∀ off w : Nat, off + w ≤ 56 →
      load m' (n.ptr + off) w = load m (n.ptr + off) w := by
    intro off w fits
    apply loadCongr
    intro i hi
    rw [Nat.add_assoc]
    exact agree (off + i) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi off) fits)
  exact ⟨(eq 16 8 (by decide)).trans f.keyCap,
    fun hk => (eq 0 8 (by decide)).trans (f.key hk),
    (eq 24 1 (by decide)).trans f.tag,
    fun ht => (eq 48 8 (by decide)).trans (f.valueCap ht),
    fun ht hv => (eq 32 8 (by decide)).trans (f.value ht hv), link⟩

theorem transfer {m m' : Memory} {ns : List Node} (ok : Linked m ns)
    (agree : ∀ b ∈ allocations ns, ∀ i < b.size, m' (b.base + i) = m (b.base + i)) :
    Linked m' ns := by
  induction ns with
  | nil => exact trivial
  | cons a tail ih =>
    change Fields m a (head tail) ∧ Linked m tail at ok
    have node : ∀ i < 72, m' (a.ptr + i) = m (a.ptr + i) :=
      agree (nodeBlock a) (by simp [allocations])
    have link : load m' (a.ptr + 56) 8 = load m (a.ptr + 56) 8 := by
      apply loadCongr
      intro i hi
      rw [Nat.add_assoc]
      exact node (56 + i) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi 56) (by decide))
    exact ⟨retarget ok.1 (fun i hi => node i (Nat.lt_of_lt_of_le hi (by decide))) (link.trans ok.1.nextPtr),
      ih ok.2 (fun b hb => agree b (by simp [allocations, hb]))⟩

-- The original footprint releases the tail before the head. After
-- detachment the head is released first and the tail belongs to the frame.
private theorem reordered (h : Owned mem (n :: ns) frame) :
    Layout (allocations [n] ++ (allocations ns ++ frame)) := by
  have perm : List.Perm (allocations (n :: ns) ++ frame)
      (allocations [n] ++ (allocations ns ++ frame)) := by
    simp only [allocations, List.append_nil, List.append_assoc, List.singleton_append]
    exact List.Perm.append_left _ List.perm_middle
  exact ⟨fun b hb => h.layout.bounded b (perm.mem_iff.mpr hb),
    perm.pairwise h.layout.separate (fun apart => Or.symm apart)⟩

theorem storeFits (h : Owned mem (n :: ns) frame) : n.ptr + 56 + 8 ≤ 2^64 := by
  have bound : n.ptr + 72 ≤ 2^64 :=
    (h.layout.bounded (nodeBlock n) (by simp [allocations])).2.2
  omega

theorem unchanged (h : Owned mem (n :: ns) frame) (b : Block)
    (hb : b ∈ allocations ns ++ frame) (i : Nat) (hi : i < b.size) :
    clear mem n.ptr (b.base + i) = mem (b.base + i) := by
  have apart := (List.pairwise_append.mp (reordered h).separate).2.2
    (nodeBlock n) (by simp [allocations]) b hb
  change n.ptr + 72 ≤ b.base ∨ b.base + b.size ≤ n.ptr at apart
  apply outside
  rcases apart with above | below
  · exact .inr (Nat.le_trans (Nat.add_le_add_left (by decide : 64 ≤ 72) n.ptr)
      (Nat.le_trans above (Nat.le_add_right _ _)))
  · exact .inl (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi b.base)
      (Nat.le_trans below (Nat.le_add_right _ _)))

theorem detach (h : Owned mem (n :: ns) frame) :
    Owned (clear mem n.ptr) [n] (allocations ns ++ frame) ∧
    Owned (clear mem n.ptr) ns frame := by
  have parts : Fields mem n (head ns) ∧ Linked mem ns := h.linked
  have single : Fields (clear mem n.ptr) n 0 := by
    apply retarget parts.1 _ (cleared mem n.ptr)
    intro i hi
    exact outside mem n.ptr _ (.inl (Nat.add_lt_add_left hi n.ptr))
  have tail : Linked (clear mem n.ptr) ns :=
    transfer parts.2 (fun b hb => unchanged h b (List.mem_append_left _ hb))
  have layout := reordered h
  have rest : Layout (allocations ns ++ frame) :=
    ⟨fun b hb => layout.bounded b (List.mem_append_right _ hb),
      (List.pairwise_append.mp layout.separate).2.1⟩
  constructor
  · refine ⟨?_, ⟨single, trivial⟩, layout⟩
    intro a ha
    cases List.mem_singleton.mp ha
    exact h.valid n (.head _)
  · exact ⟨fun a ha => h.valid a (.tail n ha), tail, rest⟩

run_cmd do
  checkNativeProofAxioms ``outside
  checkNativeProofAxioms ``loadCongr
  checkNativeProofAxioms ``cleared
  checkNativeProofAxioms ``transfer
  checkNativeProofAxioms ``storeFits
  checkNativeProofAxioms ``unchanged
  checkNativeProofAxioms ``detach

end NativeProof.DetachedChain
