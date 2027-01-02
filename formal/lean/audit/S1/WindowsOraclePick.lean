import WindowsOracleScript

/-! Use the bit selected by the allocation oracle only when the
    fetched instruction offers a fork. An ordinary step is available
    under either value of the next, still unread bit. -/
namespace Makoto.S1.Cooperative.Network.Draws
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {C V : Type}

def pick (cur : Raw.Cursor C) (p : Schema.Program) (s : System C V) (data : Inputs V)
    (value : Bool) : Option (Choice V) :=
  (choices cur p s data).find? (fun d => d.bit.getD value == value)

variable {cur : Raw.Cursor C} {p : Schema.Program} {s : System C V} {data : Inputs V}
    {d : Choice V} {value : Bool}

theorem picked (h : pick cur p s data value = some d) :
    d ∈ choices cur p s data ∧ ∀ bit, d.bit = some bit → bit = value := by
  unfold pick at h
  refine ⟨List.mem_of_find?_eq_some h,fun bit read => ?_⟩
  have hit := List.find?_some h
  simpa [read] using hit

theorem available (ok : choices cur p s data ≠ []) (value : Bool) :
    ∃ d, pick cur p s data value = some d := by
  unfold pick choices
  unfold choices at ok
  dsimp only at ok ⊢
  split at ok
  · contradiction
  rename_i found
  rw [if_neg found]
  cases active : forks cur p s <;> rw [active] at ok <;>
    cases entry : data s.pool.current.id <;> simp only [entry] at ok <;> try contradiction
  all_goals cases value <;> exact ⟨_,rfl⟩

#print axioms picked
#print axioms available
end Makoto.S1.Cooperative.Network.Draws
