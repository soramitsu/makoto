import HostDepthScan

/-! Bound every reached configuration and every suspended caller.
    Budget exhaustion may still be caused by the step limit. -/
namespace Makoto.S1.Raw.Ceiling
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

variable {C : Type} {cur : Cursor C} {p : Schema.Program} {d n i : Nat} {a : Advice}
  {s : Config C} {b : Budget}

def keeps (cur : Cursor C) (p : Schema.Program) (b : Budget) (e : Event C) :=
  e.status ≠ .abort .depth ∧ valid cur p b.depth e.state

theorem noDepth {xs : Spine C} {leave : Bool} :
    unwind leave i xs ≠ .error .depth := by
  induction xs generalizing i with
  | nil => simp [unwind]
  | cons x xs ih =>
    cases x with
    | block => exact ih
    | loop l phase flag =>
      cases i with
      | succ => exact ih
      | zero => cases phase <;> simp [unwind]

theorem cons {x : Cont C} {xs : Spine C} (h : safe cur p d x) (t : spine cur p d xs) :
    spine cur p d (x::xs) := by
  intro k mem
  rcases List.mem_cons.mp mem with rfl | inside
  · exact h
  · exact t k inside

theorem block {xs : Block} (ok : fits p d xs) : safe cur p d (.block (cur.start xs)) := by
  simpa only [safe,cur.init] using ok

theorem action {op : Op} (ok : valid cur p b.depth s)
    (pass : allowed p (b.depth - (s.saved.length+1)) op) : keeps cur p b (act cur b s op) := by
  obtain ⟨lt,now,rest⟩ := ok
  cases op with
  | next | switch => exact ⟨by simp [act],lt,now,rest⟩
  | fault why => exact ⟨by simpa [act,stop] using pass,lt,now,rest⟩
  | enter code => exact ⟨by simp [act,moving],lt,cons (block pass) now,rest⟩
  | loop l => exact ⟨by simp [act,moving],lt,cons (x := .loop l .top true) pass now,rest⟩
  | jump i leave =>
    rw [act]
    cases result : unwind leave i s.live.stack with
    | error why =>
      have ne : why ≠ .depth := by rintro rfl; exact noDepth result
      exact ⟨by simpa using ne,lt,now,rest⟩
    | ok => exact ⟨by simp [moving],lt,jump now result,rest⟩
  | call fid lock fold code =>
    change 0 < _ ∧ fits p _ code at pass
    have room : s.saved.length+1 < b.depth := by omega
    rw [act,if_neg (Nat.not_le.mpr room)]
    refine ⟨by simp,room,?_,now,rest⟩
    intro k mem
    have eq : k = .block (cur.start code) := List.mem_singleton.mp mem
    subst k
    apply block
    simpa [Nat.sub_sub] using pass.2
  | ret =>
    rw [act]
    cases saved' : s.saved with
    | nil => exact ⟨by simp,lt,now,rest⟩
    | cons caller more =>
      rw [saved'] at rest lt
      refine ⟨?_,by simp only [List.length_cons] at lt; exact Nat.lt_of_succ_lt lt,rest⟩
      cases s.live.unlock <;> simp

end Makoto.S1.Raw.Ceiling
