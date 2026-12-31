import HostRegistrySource

/-! Retain an unfinished slot through changes to metadata. Only a
    completed slot can be removed by a join or detach. -/
namespace Makoto.S1.Cooperative.Network.Registry
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 8192

variable {V : Type} {s : Pool V} {P Q : Nat → Prop} {c : Codes V}

variable {ts : Queue Unit V} {i : Nat}

def Pending (ts : Queue Unit V) (i : Nat) :=
  ∃ t ∈ ts, t.status.id = i ∧ t.status.result = none

def Present (s : Pool V) (i : Nat) := i = s.current.id ∨ Pending s.rest i

theorem present (ok : Valid P s) : Present s i ↔ Pending (full s) i := by
  simp [Present,Pending,full,ok.1,eq_comm]

theorem replacePending (j : Nat) (f : Meta V → Meta V)
    (same : ∀ x, (f x).id = x.id ∧ (f x).result = x.result) (slot : Pending s.rest i) :
    Pending (replace s j f).rest i := by
  obtain ⟨t,mem,atId,empty⟩ := slot
  refine ⟨_,List.mem_map_of_mem mem,?_⟩
  split
  · exact ⟨(same _).1.trans atId,(same _).2.trans empty⟩
  · exact ⟨atId,empty⟩

theorem replacePresent (j : Nat) (f : Meta V → Meta V)
    (same : ∀ x, (f x).id = x.id ∧ (f x).result = x.result) (slot : Present s i) :
    Present (replace s j f) i :=
  slot.imp_right (replacePending j f same)

theorem uniqueId (unique : (ids ts).Nodup) {t u : Thread Unit V}
    (left : t ∈ ts) (right : u ∈ ts) (same : t.status.id = u.status.id) : t = u := by
  induction ts with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp left with rfl | h
    · rcases List.mem_cons.mp right with rfl | m
      · rfl
      · exact (fresh (List.mem_map.mpr ⟨u,m,same.symm⟩)).elim
    rcases List.mem_cons.mp right with rfl | m
    · exact (fresh (List.mem_map.mpr ⟨t,h,same⟩)).elim
    exact ih rest h m

theorem retained (ok : Valid P s) (slot : Present s i) (j : Nat) (join : Bool) :
    Present (joinOrDetach s j join) i := by
  unfold joinOrDetach
  split
  · exact slot
  · rename_i t found
    split
    · rename_i v done
      apply Or.imp_right _ slot
      rintro ⟨u,mem,eq,live⟩
      refine ⟨u,List.mem_filter.mpr ⟨mem,bne_iff_ne.mpr ?_⟩,eq,live⟩
      intro same
      have hit := List.find?_some found
      have id : t.status.id = j := beq_iff_eq.mp hit
      have nodup := (head.mp ok).2.2.2.2.2.1
      have identical := uniqueId nodup mem (List.mem_of_find?_eq_some found)
        (same.trans id.symm)
      subst t
      rw [live] at done
      contradiction
    · split
      · exact slot
      · exact replacePresent j (fun m => {m with detached := true}) (fun _ => ⟨rfl,rfl⟩) slot

theorem put (m : Meta V) (h : Pending s.rest i) : Pending (save s m).rest i := by
  obtain ⟨t,mem,id,live⟩ := h
  exact ⟨t,(saved s m).mem_iff.mpr (.tail _ mem),id,live⟩

theorem selected (h : Pending s.rest i) (live : (schedule c s).stop = .live) :
    Present (schedule c s) i := by
  cases clear : s.locks with
  | cons => simp [schedule,clear,invalid] at live
  | nil =>
    cases found : pick s.seed s.rest with
    | none => simp [schedule,clear,found] at live
    | some p =>
      by_cases same : i = p.task.status.id
      · left
        simp only [schedule,clear,List.isEmpty_nil,Bool.not_true,Bool.false_eq_true,↓reduceIte,found]
        have id (t : Pool V) (v : Option V) : (record t v).current.id = t.current.id := by
          cases v <;> rfl
        rw [id]
        split <;> exact same
      · right
        rw [(scheduleReady c s clear p found).2.2.2]
        obtain ⟨t,mem,id,openSlot⟩ := h
        exact ⟨t,List.mem_filter.mpr ⟨mem,bne_iff_ne.mpr (id ▸ same)⟩,id,openSlot⟩

#print axioms present
#print axioms replacePending
#print axioms retained
#print axioms selected
end Makoto.S1.Cooperative.Network.Registry
