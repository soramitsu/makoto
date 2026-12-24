import LoanMachineSchedule

/-! Direct whole-root exclusive loans leave no readable value in a
suspended frame. Slices keep the original backing object, length and
vector capacity. Projected loans keep the enclosing root. This module
proves that every permutation of a checked set of replies restores the
same frame from these vacant slots as from the inactive snapshot. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Vacancy
set_option autoImplicit false
set_option maxHeartbeats 5000000

def direct (l : Loan) := l.exclusive && l.place.path.isEmpty && !l.asSlice

def hidden (ls : List Loan) (i : Nat) := ls.any (fun l => direct l && l.place.root == i)

def erase (ls : List Loan) (s : Frame) : Frame := fun i =>
  if hidden ls i then none else s i

variable {ls gs all : List Loan} {s base entry out t : Frame} {l a : Loan} {i : Nat}
  {p : Path} {x y z : Value}

theorem vacant (member : l ∈ ls) (whole : direct l = true) :
    erase ls s l.place.root = none := by
  have h : hidden ls l.place.root = true := List.any_eq_true.mpr ⟨_,member,by simp [whole]⟩
  exact if_pos h

theorem untouched (clear : hidden ls i = false) : erase ls s i = s i := by
  simp [erase,clear]

theorem permute (perm : ls.Perm gs) : erase ls s = erase gs s := by
  funext i
  have h : hidden ls i = true ↔ hidden gs i = true := by
    simp only [hidden,List.any_eq_true,perm.mem_iff]
  rw [erase,erase,Bool.eq_iff_iff.mpr h]

private theorem away (h : Separated base a l) (whole : direct l = true) :
    l.place.root ≠ a.place.root := by
  simp only [direct,Bool.and_eq_true,List.isEmpty_iff] at whole
  have right : separate base a.place.path [] = false := by
    cases a.place.path with
    | nil => rfl
    | cons hd tl => cases hd <;> cases tl <;> rfl
  rintro eq
  rcases h with h | h
  · simp [apart,eq,whole.1.1,whole.1.2,right] at h
  · simp [apart,eq,whole.1.1,whole.1.2,separate] at h

private theorem head_clear (h : Pending all base entry out s (a::ls)) :
    hidden ls a.place.root = false := by
  apply Bool.eq_false_iff.mpr
  intro hp
  obtain ⟨b,mem,yes⟩ := List.any_eq_true.mp hp
  obtain ⟨whole,same⟩ := Bool.and_eq_true_iff.mp yes
  exact away ((List.pairwise_cons.mp h.paired).1 b mem) whole (eq_of_beq same)

private theorem linked (h : Pending all base entry out s (a::ls))
    (focus : Focus s a p x) : Focus (erase ls s) a p x := by
  have stable : ∀ i, protectedSlot all i → erase ls s i = s i := by
    intro j keep
    apply untouched
    apply Bool.eq_false_iff.mpr
    intro hidden'
    obtain ⟨b,mem,yes⟩ := List.any_eq_true.mp hidden'
    simp only [direct,Bool.and_eq_true,beq_iff_eq] at yes
    exact keep b (h.sub _ (List.mem_cons_of_mem a mem)) yes.1.1.1 yes.2.symm
  refine ⟨focus.linked.stable h.fixed.stable (h.sub _ List.mem_cons_self) stable,?_⟩
  rw [untouched (head_clear h)]
  exact focus.source

private theorem edit_commutes (clear : hidden ls a.place.root = false) :
    replace (erase ls s) a p z = erase ls (replace s a p z) := by
  unfold replace
  rw [untouched clear]
  funext j
  by_cases same : j = a.place.root
  · subst j
    simp [erase,setSlot,clear]
  simp [erase,setSlot,same]

private theorem keep (nd : direct a = false) : erase (a::ls) s = erase ls s := by
  funext i
  simp [erase,hidden,nd]

private theorem install (whole : direct a = true) (focus : Focus s a p x)
    (conv : Repack a.asSlice x y z) (clear : hidden ls a.place.root = false) :
    write (erase (a::ls) s) a y = some (erase ls (replace s a p z)) := by
  simp [direct] at whole
  have atRoot : p = .here := by
    have linked' := focus.linked
    rw [whole.1.2] at linked'
    cases linked'
    rfl
  have same : z = y := by
    rw [whole.2] at conv
    cases conv
    rfl
  subst z p
  have assignRoot : write (erase (a::ls) s) a y =
      some (setSlot (erase (a::ls) s) a.place.root (some y)) := by
    rcases a with ⟨f,⟨r,path⟩,ex,slice⟩
    simp only at whole
    rw [whole.1.2,whole.2]
    rfl
  rw [assignRoot,Option.some.injEq]
  funext j
  by_cases eq : j = a.place.root
  · subst j
    simp [erase,replace,setSlot,clear,Path.put]
  simp [erase,hidden,replace,setSlot,eq,Ne.symm eq]

private theorem advance (h : Pending all base entry out s (a::ls))
    (step : Action out s a t) :
    restore out (a::ls) (erase (a::ls) s) = restore out ls (erase ls t) := by
  cases step with
  | skip ex =>
    rw [keep (by simp [direct,ex] : direct a = false)]
    simp [restore,ex]
  | edit ex focus reply conv size live =>
    rw [restore,if_pos ex]
    simp only [bind,reply,Option.bind_some]
    cases whole : direct a with
    | false =>
      rw [keep whole,(linked h focus).writes conv size,edit_commutes (head_clear h)]
      rfl
    | true =>
      rw [install whole focus conv (head_clear h)]
      rfl

theorem restore_same (h : Pending all base entry out s ls) :
    restore out ls (erase ls s) = restore out ls s := by
  induction ls generalizing s with
  | nil => rfl
  | cons a ls ih =>
    obtain ⟨_,step⟩ := (h.valid a List.mem_cons_self).step
    rw [advance h step,step.restore]
    exact ih (h.tail step)

theorem ordered (init : snapshot s base ls = some entry) (answers : Replies ls entry out)
    (perm : ls.Perm gs) : restore out gs (erase ls s) = restore out ls s := by
  have h := pending init answers
  rw [permute perm,restore_same (h.reorder perm),h.agrees perm]

end Makoto.S1.Loans.Nested.Borrow.Joint.Vacancy
