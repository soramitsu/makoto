import WindowsWorkerWait
import CooperativeNetwork

/-! Reconstruct Windows identities from the ordered task-list trace.
    Successful starts advance both counters. An allocation failure
    advances neither. A creation rollback consumes a Windows ID but
    leaves the cooperative handle unissued. -/
namespace Makoto.S1.Cooperative.Lifecycle.Windows.Numbering
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {V : Type}

structure Names where
  next : Nat
  key : Nat → Nat

def root : Names := ⟨2,id⟩

def advance (m : Names) : Change V → Names
  | .spawn _ => {m with next := m.next + 1}
  | .skip => {m with key := fun i => if i < m.next then m.key i else m.key i + 1}
  | _ => m

def decode (xs : List (Change V)) := xs.foldl advance root

structure Aligned (m : Names) (last : Nat) : Prop where
  base : 1 < m.next
  rootId : m.key 1 = 1
  order : ∀ i j, i < j → m.key i < m.key j
  tail : ∀ d, m.key (m.next + d) = last + 1 + d

variable {s t : Links.State V} {m : Names} {a : Change V} {xs ys : List (Change V)}

theorem initial : Aligned root 1 := ⟨by decide,rfl,fun _ _ h => h,fun _ => rfl⟩

theorem single (ok : Aligned m s.last) (h : Links.Step s a t) :
    Aligned (advance m a) t.last ∧ m.next ≤ (advance m a).next ∧
    ∀ i, i < m.next → (advance m a).key i = m.key i := by
  cases h with
  | fail | update => exact ⟨ok,Nat.le_refl _,fun _ _ => rfl⟩
  | rollback owner room =>
    rw [Links.undone]
    refine ⟨⟨ok.base,by simp [advance,ok.base,ok.rootId],?_,?_⟩,
      Nat.le_refl _,fun i h => if_pos h⟩
    · intro i j lt
      have ordered := ok.order i j lt
      simp only [advance]
      split <;> split <;> omega
    · intro d
      simp only [advance,if_neg (Nat.not_lt.mpr (Nat.le_add_right m.next d)),ok.tail]
      omega
  | launch owner room =>
    refine ⟨⟨Nat.lt_succ_of_lt ok.base,ok.rootId,ok.order,?_⟩,
      Nat.le_succ _,fun _ _ => rfl⟩
    intro d
    simpa only [advance,Links.link,Nat.add_assoc] using ok.tail (1+d)

theorem many (ok : Aligned m s.last) (run : Links.Trace s xs t) :
    Aligned (xs.foldl advance m) t.last ∧ m.next ≤ (xs.foldl advance m).next ∧
    ∀ i, i < m.next → (xs.foldl advance m).key i = m.key i := by
  induction run generalizing m with
  | nil => exact ⟨ok,Nat.le_refl _,fun _ _ => rfl⟩
  | cons h _ ih =>
    obtain ⟨valid,le,same⟩ := single ok h
    obtain ⟨last,bound,stable⟩ := ih valid
    exact ⟨last,Nat.le_trans le bound,fun i lt =>
      (stable i (Nat.lt_of_lt_of_le lt le)).trans (same i lt)⟩

theorem aligned (run : Links.Trace Links.start xs s) : Aligned (decode xs) s.last :=
  (many initial run).1

theorem permanent (past : Links.Trace Links.start xs s) (later : Links.Trace s ys t)
    (i : Nat) (old : i < (decode xs).next) :
    (decode (xs ++ ys)).key i = (decode xs).key i := by
  rw [decode,List.foldl_append]
  exact (many (aligned past) later).2.2 i old

theorem nextId {last : Nat} (ok : Aligned m last) : m.key m.next = last + 1 := ok.tail 0

private theorem grow (run : Links.Trace s xs t) (m : Names) (i : Nat) :
    m.key i ≤ (xs.foldl advance m).key i := by
  induction run generalizing m with
  | nil => exact Nat.le_refl _
  | @cons s r t a xs _ _ ih =>
    refine Nat.le_trans ?_ (ih (advance m a))
    cases a <;> simp [advance]
    split <;> omega

/-- No current or future cooperative ID denotes a creation gap. -/
theorem gap (past : Links.Trace Links.start xs s) (owner : Nat)
    (room : s.last + 1 < 2^64)
    (later : Links.Trace (Links.rollback s owner) ys t) (i : Nat) :
    (decode (xs ++ .skip :: ys)).key i ≠ s.last + 1 := by
  let old := decode xs
  let mid := advance old (Change.skip (V := V))
  have ok : Aligned old s.last := aligned past
  have start : Aligned mid (Links.rollback s owner).last :=
    (single ok (.rollback owner room)).1
  obtain ⟨sane,_,stable⟩ := many start later
  rw [decode,List.foldl_append,List.foldl_cons]
  change (ys.foldl advance mid).key i ≠ s.last + 1
  by_cases prev : i < old.next
  · rw [stable i prev]
    have less := ok.order _ _ prev
    simpa [mid,advance,prev,nextId ok] using Nat.ne_of_lt less
  have first : s.last + 1 < mid.key mid.next := by
    rw [nextId start,Links.undone]
    exact Nat.lt_succ_self _
  have bound := grow later mid mid.next
  have atLeast : mid.next ≤ i := Nat.le_of_not_lt prev
  rcases Nat.eq_or_lt_of_le atLeast with rfl | lt
  · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le first bound)
  exact Nat.ne_of_gt (Nat.lt_trans (Nat.lt_of_lt_of_le first bound) (sane.order _ _ lt))

#print axioms initial
#print axioms single
#print axioms many
#print axioms aligned
#print axioms permanent
#print axioms nextId
#print axioms gap
end Makoto.S1.Cooperative.Lifecycle.Windows.Numbering
