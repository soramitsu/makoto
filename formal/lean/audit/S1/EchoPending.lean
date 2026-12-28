import EchoAtomicBalance

/-! Every outstanding increment belongs to a live task. A refused
    request is owned by the parent, a successful one by its worker.
    The table index, including its freshness bound, is part of the
    invariant. A retired or reaped worker cannot owe an increment. -/

namespace Makoto.S1.EchoCounter
open Schema EchoShared SharedCells Tasks Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 4000000

structure Role (Q : Type) where
  legal : Nat → Q → Prop
  due : Q → Bool

def owner (i : Nat) : Option Nat := if i = mainId then none else some i

theorem distinct {i l : Nat} (same : owner i = owner l) : i = l := by
  unfold owner at same
  split at same <;> split at same <;> simp_all

variable {Q : Type} {roles : Role Q} {h : Table (Thread Q V)} {w left : Pending}
  {i tag : Nat} {q z : Q}

structure Tracked (roles : Role Q) (h : Table (Thread Q V)) (w : Pending) : Prop where
  fresh : mainId < h.next
  unique : w.Nodup
  ready : ∀ {i tag q}, h.read i = some (.live tag q) →
    i < h.next ∧ roles.legal i q ∧ (owner i ∈ w ↔ roles.due q = true)
  held : ∀ x ∈ w, ∃ i tag q, owner i = x ∧ h.read i = some (.live tag q)

def settled (roles : Role Q) (h : Table (Thread Q V)) :=
  ∀ i tag q, h.read i = some (.live tag q) → roles.due q = false

theorem Tracked.empty (v : Tracked roles h w) : w = [] ↔ settled roles h := by
  rw [List.eq_nil_iff_forall_not_mem]
  constructor
  · intro clear i tag q live
    have eq := (v.ready live).2.2
    exact Bool.eq_false_iff.mpr fun yes => clear _ (eq.mpr yes)
  · intro ok x mem
    obtain ⟨i,t,q,rfl,live⟩ := v.held x mem
    have yes := (v.ready live).2.2.mp mem
    rw [ok i t q live] at yes
    contradiction

theorem Tracked.initial (ok : roles.legal mainId q) (clear : roles.due q = false) :
    Tracked roles (Table.empty.push (.live tag q)) [] := by
  refine ⟨by exact Nat.lt_succ_self 1, by simp, ?_, by simp⟩
  intro i t z read
  simp [Table.empty,Table.push,Table.put] at read
  obtain ⟨rfl,rfl,rfl⟩ := read
  exact ⟨by exact Nat.lt_succ_self 1,ok,by simp [clear]⟩

theorem Tracked.resume (v : Tracked roles h w) (live : h.read i = some (.live tag q))
    (ok : roles.legal i z) (owed : owner i ∈ left ↔ roles.due z = true)
    (uniq : left.Nodup) (outside : ∀ x, x ≠ owner i → (x ∈ left ↔ x ∈ w)) :
    Tracked roles (h.put i (some (.live tag z))) left := by
  refine ⟨v.fresh,uniq,?_,?_⟩
  · intro l t y read
    by_cases eq : l = i
    · subst l
      simp [Table.put] at read
      obtain ⟨rfl,rfl⟩ := read
      exact ⟨(v.ready live).1,ok,owed⟩
    · obtain ⟨lt,legal,due⟩ := v.ready (i := l) (tag := t) (q := y)
        (by simpa [Table.put,eq] using read)
      exact ⟨lt,legal,(outside _ (fun e => eq (distinct e))).trans due⟩
  · intro x mem
    by_cases eq : x = owner i
    · exact ⟨i,tag,z,eq.symm,by simp [Table.put]⟩
    obtain ⟨l,t,y,rfl,read⟩ := v.held x ((outside _ eq).mp mem)
    have ne : l ≠ i := fun e => eq (congrArg owner e)
    exact ⟨l,t,y,rfl,by simpa [Table.put,ne] using read⟩

theorem Tracked.keep (v : Tracked roles h w) (live : h.read i = some (.live tag q))
    (ok : roles.legal i z) (preserved : roles.due z = roles.due q) :
    Tracked roles (h.put i (some (.live tag z))) w :=
  v.resume live ok (by rw [preserved]; exact (v.ready live).2.2) v.unique (by simp)

theorem Tracked.retire {item : Option (Thread Q V)} (v : Tracked roles h w)
    (free : owner i ∉ w) (dead : ∀ t y, item ≠ some (.live t y)) :
    Tracked roles (h.put i item) w := by
  refine ⟨v.fresh,v.unique,?_,?_⟩
  · intro l t y read
    by_cases eq : l = i
    · subst l
      exact False.elim (dead t y (by simpa [Table.put] using read))
    exact v.ready (by simpa [Table.put,eq] using read)
  · intro x mem
    obtain ⟨l,t,y,rfl,read⟩ := v.held x mem
    have ne : l ≠ i := by rintro rfl; contradiction
    exact ⟨l,t,y,rfl,by simpa [Table.put,ne] using read⟩

theorem Tracked.reap {x : V} (v : Tracked roles h w) (done : h.read i = some (.done tag x)) :
    Tracked roles (h.put i none) w := by
  apply v.retire _ (by simp)
  intro mem
  obtain ⟨l,t,y,eq,read⟩ := v.held _ mem
  rw [distinct eq,done] at read
  cases read

theorem Tracked.child (v : Tracked roles h w) (ok : roles.legal h.next z)
    (due : roles.due z = true) :
    Tracked roles (h.push (.live tag z)) (some h.next :: w) := by
  have ne : h.next ≠ mainId := Nat.ne_of_gt v.fresh
  have own : owner h.next = some h.next := by simp [owner,ne]
  have lt : ∀ x ∈ w, x ≠ some h.next := by
    intro x mem eq
    obtain ⟨l,t,y,e,read⟩ := v.held _ mem
    exact (Nat.ne_of_lt (v.ready read).1) (distinct (e.trans (eq.trans own.symm)))
  refine ⟨Nat.lt_succ_of_lt v.fresh,List.nodup_cons.mpr ⟨fun mem => lt _ mem rfl,v.unique⟩,?_,?_⟩
  · intro l t y read
    by_cases same : l = h.next
    · subst l
      simp [Table.push,Table.put] at read
      obtain ⟨rfl,rfl⟩ := read
      exact ⟨Nat.lt_succ_self _,ok,by simp [own,due]⟩
    · obtain ⟨bound,legal,owed⟩ := v.ready (i := l) (tag := t) (q := y)
        (by simpa [Table.push,Table.put,same] using read)
      have diff : owner l ≠ some h.next := fun e => same (distinct (e.trans own.symm))
      exact ⟨Nat.lt_succ_of_lt bound,legal,by simp [diff,owed]⟩
  · intro x mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact ⟨h.next,tag,z,own,by simp [Table.push,Table.put]⟩
    obtain ⟨l,t,y,rfl,read⟩ := v.held x old
    have diff := Nat.ne_of_lt (v.ready read).1
    exact ⟨l,t,y,rfl,by simpa [Table.push,Table.put,diff] using read⟩

#print axioms Tracked.empty
#print axioms Tracked.child
end Makoto.S1.EchoCounter
