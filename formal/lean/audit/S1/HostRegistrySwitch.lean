import HostRegistry

/-! Switching tasks only changes the position of the selected slot.
    Finishing a worker revokes its stack even if its result must be
    retained for a later join. -/
namespace Makoto.S1.Cooperative.Network.Registry
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 8192

variable {V : Type} {s : Pool V} {P Q : Nat → Prop} {c : Codes V}

theorem scheduleLive (ok : Listed P s.next s.rest) (live : (schedule c s).stop = .live) :
    Valid P (schedule c s) := by
  cases clear : s.locks with
  | cons => simp [schedule,clear,invalid] at live
  | nil =>
    cases found : pick s.seed s.rest with
    | none => simp [schedule,clear,found] at live
    | some p =>
      have kept := permuted ok (permutes _ _ _ found ok.1)
      obtain ⟨unique,pos,lt,has,rest⟩ := cons.mp kept
      have act := (scheduleReady c s clear p found).1
      have eq := (scheduleReady c s clear p found).2.2.2
      have same : (schedule c s).current.id = p.task.status.id ∧
          (schedule c s).current.result = p.task.status.result ∧
          (schedule c s).next = s.next := by
        simp only [schedule,clear,List.isEmpty_nil,Bool.not_true,Bool.false_eq_true,↓reduceIte,found]
        unfold record
        split <;> split <;> exact ⟨rfl,rfl,rfl⟩
      apply head.mpr
      rw [eq,same.1,same.2.2]
      exact ⟨act.2.2,unique,pos,lt,has (same.2.1.symm.trans act.2.2),rest⟩

theorem switched (ok : Valid P s) (live : (schedule c (save s s.current)).stop = .live) :
    Valid P (schedule c (save s s.current)) :=
  scheduleLive (permuted ok.2 (saved s s.current)) live

theorem finished (ok : Valid P s) (v : V) (live : (finish c s v).stop = .live)
    (send : ∀ i, i ≠ s.current.id → i < s.next → P i → Q i) :
    Valid Q (finish c s v) := by
  obtain ⟨_,unique,pos,lt,_,others⟩ := head.mp ok
  have ready : Listed Q s.next s.rest := by
    refine lift others (Nat.le_refl _) ?_
    intro i mem
    exact send i (by rintro rfl; exact unique mem)
  unfold finish at live ⊢
  split
  · split at live
    · contradiction
    · contradiction
  · rename_i other
    rw [if_neg other] at live
    refine scheduleLive ?_ live
    split
    · exact (edited ready _ (fun m => m.woken v) (fun _ => ⟨rfl,rfl⟩)).1
    · split
      · exact ready
      · refine permuted ?_ (saved _ _)
        exact cons.mpr ⟨unique,pos,lt,by simp,ready⟩

theorem update (ok : Valid P s) (i : Nat) (f : Meta V → Meta V)
    (same : ∀ x, (f x).id = x.id ∧ (f x).result = x.result) :
    Valid P (replace s i f) := by
  obtain ⟨live,unique,pos,lt,has,others⟩ := head.mp ok
  obtain ⟨kept,eq⟩ := edited others i f same
  exact head.mpr ⟨live,by rw [eq]; exact unique,pos,lt,has,kept⟩

theorem removed (ok : Valid P s) (i : Nat) : Valid P (remove s i) :=
  ⟨ok.1,shrink ok.2 (List.filter_sublist.cons_cons _)⟩

theorem blocked (ok : Valid P s) (r : Meta V × Option V)
    (same : r.1.id = s.current.id ∧ r.1.result = s.current.result) : Valid P (block s r) := by
  obtain ⟨live,unique,pos,lt,has,others⟩ := head.mp ok
  have kept : Valid P {s with current := r.1} := by
    apply head.mpr
    simp only [same.1,same.2]
    exact ⟨live,unique,pos,lt,has,others⟩
  unfold block record
  split <;> exact kept

#print axioms scheduleLive
#print axioms switched
#print axioms finished
#print axioms update
#print axioms removed
#print axioms blocked
end Makoto.S1.Cooperative.Network.Registry
