import HostScheduleResultOther

/-! A context switch either selects the buffered owner or retains it. A
    different worker returning cannot transfer a second value to that owner. -/
namespace Makoto.S1.Cooperative.Network.Registry.Simulation.Results
open Schema
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {C V : Type} {cur : Raw.Cursor C} {p : Schema.Program} {b : Raw.Budget}
    {s : Pool V} {R : Nat → V → Prop} {P : Nat → Prop}
    {x : System C V} {a : Answer V} {c : Codes V} {y : Raw.Config C}
    {t u : Table C V} {op : Op} {e : Raw.Event C}

variable {i : Nat} {v : V}

theorem yieldOne (unique : (ids s.rest).Nodup) (h : Buffered s i v)
    (live : (schedule c s).stop = .live) : Preserved (schedule c s) i v := by
  obtain ⟨j,mem,rfl,ready⟩ := h
  rcases place (c := c) unique (scheduledLive live) mem ready with ⟨got,_⟩ | later
  · exact .inr ⟨by rw [got.1],by rw [got.1],got.2.1⟩
  exact .inl ⟨j,later.1,rfl,ready⟩

theorem yieldSaved (valid : Valid P s) (h : Buffered s i v)
    (live : (switchOut c s).stop = .live) : Preserved (switchOut c s) i v := by
  unfold switchOut at *
  cases status : s.stop <;> rw [status] at live
  · have uniq := (permuted valid.2 (saved s s.current)).1
    exact yieldOne uniq (keepSaved h _) live
  all_goals exact .inl h

theorem yieldReturn (valid : Valid P s) (h : Buffered s i v) (w : V)
    (live : (finish c s w).stop = .live) : Preserved (finish c s w) i v := by
  have clear := (head.mp valid).2.2.2.2.2
  unfold finish at live ⊢
  split
  · rename_i main
    rw [if_pos main] at live
    contradiction
  rename_i worker
  rw [if_neg worker] at live
  cases hit : waitingFor s with
  | some j =>
    unfold waitingFor at hit
    simp only [hit] at live ⊢
    have wait := List.find?_some hit
    have listed := update valid j.status.id (fun m => m.woken w) (fun _ => ⟨rfl,rfl⟩)
    refine yieldOne (head.mp listed).2.2.2.2.2.1 (preserveEdit h _ _ ?_) live
    intro m eq same _ _ _
    obtain ⟨q,mem,slot,_,ready,_⟩ := h
    have id := eq.symm.trans (same.trans slot.symm)
    cases uniqueId clear.1 (List.mem_of_find?_eq_some hit) mem id
    simp [ready] at wait
  | none =>
    unfold waitingFor at hit
    simp only [hit] at live ⊢
    split
    · rename_i detached
      rw [if_pos detached] at live
      exact yieldOne clear.1 h live
    · rename_i attached
      rw [if_neg attached] at live
      have unique := valid.2.1
      refine yieldOne ?_ (keepSaved h _) live
      exact ((saved s {s.current with result := some w}).map (fun (t : Thread Unit V) => t.status.id)).nodup_iff.mpr unique

#print axioms yieldOne
#print axioms yieldSaved
#print axioms yieldReturn
end Makoto.S1.Cooperative.Network.Registry.Simulation.Results
