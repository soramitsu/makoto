import WindowsOraclePick

/-! A positive allocation draw can still be refused at the task limit.
    The script follows the counter change of the cooperative spawn.
    A non-spawn consumes no draw and preserves the supplied answer. -/
namespace Makoto.S1.Cooperative.Network.Draws
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {C V : Type} {cur : Raw.Cursor C} {p : Schema.Program} {s : System C V}
    {data : Inputs V} {d : Choice V} {value : Bool}

private theorem present (h : pick cur p s data value = some d) :
    (s.stack s.pool.current.id).isNone = false := by
  cases atPC : (s.stack s.pool.current.id).isNone with
  | false => rfl
  | true => simp [pick,choices,atPC] at h

private theorem advanced (pool : Pool V) (request : Bool) :
    (spawn pool request).next ≠ pool.next ↔
      request = true ∧ (liveOthers pool).length + 1 < 4096 := by
  rw [← started]
  unfold spawn
  split <;> simp [answer,save]

theorem forkPick (h : pick cur p s data value = some d) (active : forks cur p s = true) :
    d.bit = some value ∧ d.answer.allocation = value ∧
    ∃ a issued denied, data s.pool.current.id = .fork a issued denied ∧
      d.answer = {a with allocation := value} ∧
      d.rest = advance data s.pool.current.id
        (if (spawn s.pool d.answer.allocation).next ≠ s.pool.next then issued else denied) := by
  have atPC := present h
  cases entry : data s.pool.current.id with
  | done | step => simp [pick,choices,atPC,active,entry] at h
  | fork a issued denied =>
    cases value <;> simp [pick,choices,atPC,active,entry] at h <;> subst d
    all_goals
      refine ⟨rfl,rfl,a,issued,denied,rfl,rfl,?_⟩
      simp [advanced]

theorem stepPick (h : pick cur p s data value = some d) (inactive : forks cur p s = false) :
    d.bit = none ∧
    ∃ next, data s.pool.current.id = .step d.answer next ∧
      d.rest = advance data s.pool.current.id next ∧
      ∀ bit, pick cur p s data bit = some d := by
  have atPC := present h
  cases entry : data s.pool.current.id with
  | done | fork => simp [pick,choices,atPC,inactive,entry] at h
  | step a next =>
    simp [pick,choices,atPC,inactive,entry] at h
    subst d
    refine ⟨rfl,next,rfl,rfl,?_⟩
    simp [pick,choices,atPC,inactive,entry]

#print axioms forkPick
#print axioms stepPick
end Makoto.S1.Cooperative.Network.Draws
