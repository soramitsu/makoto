import LoanWrites

/-!
A successful call snapshot plus a matching reply for every writable
argument suffices to restore all roots. The shared arguments may be
interleaved arbitrarily, and need no reply at all.
-/

namespace Makoto.S1.Loans.Regions

variable {s t seed entry out : Frame} {a b w : Patch} {ws zs : List Patch}
  {ls gs : List Loan} {site : Site}

theorem Separated.symm (h : Separated a b) : Separated b a :=
  fun i k hb ha => h i k ha hb

theorem Applied.reorder (h : Applied ws s t) (p : ws.Perm zs) : Applied zs s t :=
  ⟨h.shape,fun w mem => h.written w (p.mem_iff.mpr mem),
    fun i k no => h.outside i k (fun w mem => no w (p.mem_iff.mp mem))⟩

theorem restore_ready (ready : ∀ w ∈ ws, Ready w s out)
    (sep : ws.Pairwise Separated) :
    ∃ t, restore out (ws.map Patch.loan) s = some t ∧ Applied ws s t := by
  induction ws generalizing s with
  | nil => exact ⟨s,rfl,Shape.refl s,by simp,fun _ _ _ => rfl⟩
  | cons w ws ih =>
    have first := ready w List.mem_cons_self
    obtain ⟨t,written,ok⟩ := first.write
    obtain ⟨apart,rest⟩ := List.pairwise_cons.mp sep
    obtain ⟨u,finished,body⟩ := ih
      (fun x h => (ready x (List.mem_cons_of_mem _ h)).again ok.shape) rest
    refine ⟨u,?_,ok.cons body apart⟩
    simp [restore,show w.loan.exclusive = true from rfl,
      show w.loan.formal = w.formal from rfl,first.1.2.1,written,finished]

theorem filter_shared (s out : Frame) (ls : List Loan) :
    restore out ls s = restore out (ls.filter Loan.exclusive) s := by
  induction ls generalizing s with
  | nil => rfl
  | cons l ls ih =>
    cases ex : l.exclusive <;> simp [restore,List.filter,ex,ih]

private theorem pairwise (s : Frame) (ls : List Loan) :
    pairs s ls = true ↔ ls.Pairwise (fun a b => apart s a b = true) := by
  induction ls with
  | nil => simp [pairs]
  | cons _ _ ih => simp [pairs,List.pairwise_cons,List.all_eq_true,ih]

structure Recorded (ls : List Loan) (ws : List Patch) (s out : Frame) : Prop where
  bindings : ls.filter Loan.exclusive = ws.map Patch.loan
  replies : ∀ w ∈ ws, w.Matches s out

theorem Recorded.checked (record : Recorded ls ws s out) (ok : snapshot s seed ls = some entry) :
    (∀ w ∈ ws, Ready w s out) ∧ ws.Pairwise Separated := by
  obtain ⟨pairs,_,reads⟩ := snapshot_reads ok
  have ready : ∀ w ∈ ws, Ready w s out := by
    intro w mem
    have chosen : w.loan ∈ ls.filter Loan.exclusive := by
      rw [record.bindings]
      exact List.mem_map_of_mem mem
    obtain ⟨_,read,_⟩ := reads _ (List.mem_filter.mp chosen).1
    exact ready_of_read read (record.replies _ mem)
  have checked := ((pairwise s ls).mp pairs).filter Loan.exclusive
  rw [record.bindings,List.pairwise_map] at checked
  refine ⟨ready,?_⟩
  exact checked.imp_of_mem fun {x y} hx hy h =>
    separated (record.replies x hx) (record.replies y hy) h

private theorem lift {α β : Type} (f : α → β) {xs ys : List β} (order : xs.Perm ys)
    {ws : List α} (shape : xs = ws.map f) :
    ∃ zs, ws.Perm zs ∧ ys = zs.map f := by
  induction order generalizing ws with
  | nil =>
    cases ws with
    | nil => exact ⟨[],.nil,rfl⟩
    | cons => contradiction
  | cons _ _ ih =>
    cases ws with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨rfl,eq⟩ := List.cons.inj shape
      obtain ⟨zs,p,h⟩ := ih eq
      exact ⟨x :: zs,p.cons x,by simp [h]⟩
  | swap =>
    cases ws with
    | nil => contradiction
    | cons x xs =>
      cases xs with
      | nil => simp at shape
      | cons y ys =>
        obtain ⟨rfl,eq⟩ := List.cons.inj shape
        obtain ⟨rfl,rfl⟩ := List.cons.inj eq
        exact ⟨y :: x :: ys,.swap _ _ _,rfl⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨_,p,h⟩ := ih₁ shape
    obtain ⟨_,q,eq⟩ := ih₂ h
    exact ⟨_,p.trans q,eq⟩

/-- Restore in any order, including a permutation that changes the
    relative order of mutable loans on a single vector. -/
theorem Recorded.restore_any (record : Recorded ls ws s out) (ok : snapshot s seed ls = some entry) :
    ∃ t, Applied ws s t ∧ ∀ gs, ls.Perm gs → restore out gs s = some t := by
  obtain ⟨ready,sep⟩ := record.checked ok
  obtain ⟨t,_,done⟩ := restore_ready ready sep
  refine ⟨t,done,?_⟩
  intro gs perm
  obtain ⟨zs,order,shape⟩ := lift Patch.loan (perm.filter Loan.exclusive) record.bindings
  have sep' : zs.Pairwise Separated := (order.pairwise_iff (fun h => h.symm)).mp sep
  obtain ⟨u,written,same⟩ := restore_ready
    (fun x mem => ready x (order.mem_iff.mpr mem)) sep'
  rw [filter_shared,shape,written,(done.reorder order).unique same]

def install (site : Site) (t : Frame) (v : Value) : Frame :=
  match site.dst with
  | none => t
  | some i => setSlot t i (some v)

theorem Recorded.resume_any (record : Recorded site.loans ws s out)
    (ok : site.enter (some s) = some entry) (v : Value) :
    ∃ t, Applied ws s t ∧ Preserved site s (install site t v) ∧
      ∀ gs, site.loans.Perm gs →
        Site.resume {site with loans := gs} (some s) (some out) v = some (install site t v) := by
  have snap : snapshot s (site.seed s) site.loans = some entry := by
    simp only [Site.enter] at ok
    split at ok
    · exact ok
    · contradiction
  obtain ⟨t,done,orders⟩ := record.restore_any snap
  have resumed : ∀ gs, site.loans.Perm gs →
        Site.resume {site with loans := gs} (some s) (some out) v = some (install site t v) := by
    intro gs perm
    cases dst : site.dst <;> simp [Site.resume,orders gs perm,install,dst]
  exact ⟨t,done,resume_frame (resumed site.loans (.refl _)),resumed⟩

end Makoto.S1.Loans.Regions
