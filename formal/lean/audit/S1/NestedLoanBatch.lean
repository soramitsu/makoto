import NestedLoanActions

/-! From a single snapshot and callee-local replies, every permutation
of the write-backs terminates and produces the very same caller frame.
The position of a shared argument among mutable ones has no effect. -/
namespace Makoto.S1.Loans.Nested

structure Pending (all : List Loan) (base entry out s : Frame) (ls : List Loan) : Prop where
  fixed : Fixed all base s
  sub : ∀ l ∈ ls, l ∈ all
  paired : ls.Pairwise (Separated base)
  valid : ∀ l ∈ ls, Input entry out s l

inductive Walk (out : Frame) : Frame → List Loan → Frame → Prop
  | nil (s) : Walk out s [] s
  | cons {s t u l ls} : Action out s l t → Walk out t ls u → Walk out s (l::ls) u

variable {all ls gs : List Loan} {s t base entry out seed : Frame} {a b : Loan}

private theorem pairs_checked (ok : pairs base ls = true) : ls.Pairwise (Separated base) := by
  induction ls with
  | nil => exact .nil
  | cons a ls ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    exact .cons (fun b mem => .inl (List.all_eq_true.mp head b mem)) (ih tail)

theorem pending (init : snapshot base seed ls = some entry) (answers : Replies ls entry out) :
    Pending ls base entry out base ls := by
  obtain ⟨sep,stable,reads⟩ := snapshot_reads init
  exact ⟨⟨stable,fun _ _ => rfl⟩,fun _ h => h,pairs_checked sep,
    fun l h => ⟨(answers l h).1,reads l h,(answers l h).2⟩⟩

theorem Pending.reorder (h : Pending all base entry out s ls) (perm : ls.Perm gs) :
    Pending all base entry out s gs :=
  ⟨h.fixed,fun _ mem => h.sub _ (perm.mem_iff.mpr mem),
    (perm.pairwise_iff (fun sep => sep.symm)).mp h.paired,
    fun _ mem => h.valid _ (perm.mem_iff.mpr mem)⟩

theorem Pending.tail (h : Pending all base entry out s (a::ls)) (step : Action out s a t) :
    Pending all base entry out t ls := by
  obtain ⟨dis,rest⟩ := List.pairwise_cons.mp h.paired
  have head := h.sub a List.mem_cons_self
  have sub := fun l hl => h.sub l (List.mem_cons_of_mem a hl)
  exact ⟨h.fixed.after head step,sub,rest,fun b mem =>
    Input.after h.fixed (dis b mem) head (sub b mem) step
      (h.valid b (List.mem_cons_of_mem _ mem))⟩

theorem Pending.walk (h : Pending all base entry out s ls) : ∃ t, Walk out s ls t := by
  induction ls generalizing s with
  | nil => exact ⟨_,.nil _⟩
  | cons a ls ih =>
    obtain ⟨u,first⟩ := (h.valid a List.mem_cons_self).step
    obtain ⟨t,rest⟩ := ih (h.tail first)
    exact ⟨t,.cons first rest⟩

theorem Walk.restores (walk : Walk out s ls t) : restore out ls s = some t := by
  induction walk with
  | nil => rfl
  | cons act _ ih => exact (act.restore _).trans ih

theorem Pending.agrees (h : Pending all base entry out s ls) (perm : ls.Perm gs) :
    restore out ls s = restore out gs s := by
  induction perm generalizing s with
  | nil => rfl
  | cons a _ ih =>
    obtain ⟨u,act⟩ := (h.valid a List.mem_cons_self).step
    rw [act.restore,act.restore,ih (h.tail act)]
  | swap a b rest =>
    have head := List.mem_cons_self (a := b) (l := a::rest)
    have next : a ∈ b::a::rest := List.mem_cons_of_mem _ List.mem_cons_self
    have sep := (List.pairwise_cons.mp h.paired).1 _ List.mem_cons_self
    obtain ⟨_,one⟩ := (h.valid b head).step
    obtain ⟨_,two⟩ := (h.valid a next).step
    obtain ⟨_,left,right⟩ := one.swap h.fixed sep (h.sub _ head) (h.sub _ next) two
    rw [one.restore,two.restore,left.restore,right.restore]
  | trans p _ ih₁ ih₂ => exact (ih₁ h).trans (ih₂ (h.reorder p))

private theorem last (h : Pending all base entry out s (ls ++ [a]))
    (done : restore out (ls ++ [a]) s = some t) : read t a = expected entry out a := by
  induction ls generalizing s with
  | nil =>
    have inp := h.valid a List.mem_cons_self
    obtain ⟨u,act⟩ := inp.step
    rw [List.nil_append,act.restore] at done
    cases done
    exact act.readback h.fixed (h.sub a List.mem_cons_self) inp
  | cons b ls ih =>
    rw [List.cons_append] at h done
    obtain ⟨u,act⟩ := (h.valid b List.mem_cons_self).step
    exact ih (h.tail act) ((act.restore _).symm.trans done)

theorem Pending.readback (h : Pending all base entry out s ls)
    (done : restore out ls s = some t) (mem : a ∈ ls) :
    read t a = expected entry out a := by
  obtain ⟨first,rest,rfl⟩ := List.append_of_mem mem
  have perm : (first ++ a::rest).Perm (first ++ rest ++ [a]) :=
    List.perm_middle.trans (List.perm_append_singleton _ _).symm
  exact last (h.reorder perm) ((h.agrees perm).symm.trans done)

theorem restore_any (init : snapshot base seed ls = some entry) (answers : Replies ls entry out) :
    ∃ t, Walk out base ls t ∧
      (∀ a ∈ ls, read t a = expected entry out a) ∧
      (∀ addr : Dynamic.Address, addr.free base ls → addr.get t = addr.get base) ∧
      ∀ gs, ls.Perm gs → restore out gs base = some t := by
  have h := pending init answers
  obtain ⟨u,path⟩ := h.walk
  have done := path.restores
  exact ⟨u,path,fun _ mem => h.readback done mem,
    fun _ off => Dynamic.restore_preserves init done off,
    fun _ perm => (h.agrees perm).symm.trans done⟩

end Makoto.S1.Loans.Nested
