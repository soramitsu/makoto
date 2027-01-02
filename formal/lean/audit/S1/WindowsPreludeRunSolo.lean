import WindowsPausesGoals

/-! Before the first spawn, no successful switch can introduce a
    second task. In particular, a true bit at the first launch cannot
    be refused on grounds of capacity after an ordinary prefix. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Prelude
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def Alone {V : Type} (s : Pool V) := s.current.id = 1 ∧ s.rest = []

variable {V : Type} {s : Pool V} {c : Codes V} {a : Answer V}

theorem Alone.reschedule (one : Alone s)
    (live : (schedule c (save s s.current)).stop = .live) :
    Alone (schedule c (save s s.current)) := by
  have single : (save s s.current).rest = [⟨s.current,()⟩] := by
    simp [save,one.2]
  unfold schedule at live ⊢
  split
  · split at live <;> simp_all [invalid]
  · split
    · simp_all
    · rename_i p picked
      have mem := (Cooperative.selected _ _ _ picked).1
      rw [single,List.mem_singleton] at mem
      simp only [Alone,record,parked,single,mem]
      split <;> split <;> simp [answer,expire,Meta.woken,one.1]

theorem Alone.blocked (one : Alone s) {v : Meta V × Option V} (same : v.1.id = 1) :
    Alone (block s v) := by
  unfold block record
  split <;> exact ⟨same,one.2⟩

variable [DecidableEq V]

theorem Alone.synced (one : Alone s) (op : SyncOp) :
    Alone (sync c s a op) := by
  cases op <;> simp only [sync]
  all_goals
    first
    | exact one
    | apply one.blocked
      unfold park
      split <;> try exact one.1
      split <;> try exact one.1
      split <;> exact one.1
    | simp only [joinOrDetach,one.2,List.find?_nil]; exact one
    | exact ⟨one.1,by simp [answer,Network.replace,one.2]⟩
    | split <;> first | exact one | exact ⟨one.1,by simp [answer,Network.replace,one.2]⟩

theorem Alone.effect (one : Alone s) {op : Op}
    (no : (match op with | .spawn _ => true | _ => false) = false) :
    Alone (Network.effect c s a op) := by
  cases op <;> simp only [Network.effect]
  · exact one
  · contradiction
  · split <;> exact one
  · exact one.synced _
  · apply one.blocked
    unfold sleep
    dsimp only
    repeat' first | exact one.1 | split
  · exact one

theorem Alone.transit (one : Alone s) {op : Op}
    (no : (match op with | .spawn _ => true | _ => false) = false)
    {status : Raw.Status} {mark : Raw.Mark}
    (live : (Network.transit c s a op status mark).stop = .live) :
    Alone (Network.transit c s a op status mark) := by
  cases status <;> simp only [Network.transit] at live ⊢
  · exact one.effect no
  · have unlockOne : Alone (unlock s a.value) := by
      unfold unlock
      split
      · exact one
      · split <;> exact one
    have valid : Alone (match mark with
        | .wait => s | .ret => unlock s a.value | _ => Network.effect c s a op) := by
      cases mark <;> first | exact one | exact unlockOne | exact one.effect no
    split <;> try exact valid
    rename_i eq
    rw [eq] at live
    exact valid.reschedule live
  · simp [finish,one.1] at live
  · contradiction

theorem Alone.tick {C : Type} {cur : Raw.Cursor C} {p : Schema.Program} {b : Raw.Budget}
    {u : System C V} (one : Alone u.pool) (no : Draws.forks cur p u = false)
    (live : (Network.tick cur p b c u a).pool.stop = .live) :
    Alone (Network.tick cur p b c u a).pool := by
  unfold Draws.forks at no
  unfold Network.tick at live ⊢
  cases h : u.pool.stop <;> rw [h] at live <;> try exact one
  cases step : u.stack u.pool.current.id <;> rw [step] at live no
  · exact one
  · unfold commit at live ⊢
    simp only at live ⊢
    apply Alone.transit _ no live
    exact ⟨one.1,one.2⟩

#print axioms Alone.tick
#print axioms Alone.reschedule
#print axioms Alone.blocked
#print axioms Alone.synced
#print axioms Alone.effect
#print axioms Alone.transit
end Makoto.S1.Cooperative.Network.Typed.Fork.Prelude
