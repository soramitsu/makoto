import WindowsWorkerInsert

/-! Only the three attempted operations and the worker's return are
    prescribed. Reconstruct the reserving thread, the collecting thread
    and all effects, including the recipient and contents of the copy. -/
namespace Makoto.S1.Cooperative.Lifecycle.Windows.Links
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {V : Type} {v : V} {j : Nat} {es : List (Event V × Effect V)} {u : Slot V}

def JoinIntent (v : V) (es : List (Event V × Effect V)) : Prop :=
  ∃ i h a b c, es = [(.reserve i,a),(.finish v,b),(.collect h,c)] ∨
    es = [(.finish v,a),(.reserve i,b),(.collect h,c)]

theorem reconstruct (order : JoinIntent v es)
    (run : Run (some {owner := some j}) es u) : JoinOrder j v es ∧ u = none := by
  obtain ⟨i,h,a,b,c,first | second⟩ := order
  · subst es
    cases run with
    | cons start rest =>
      simp [step] at start
      obtain ⟨rfl,rfl,rfl⟩ := start
      cases rest with
      | cons finish tail =>
        simp [step] at finish
        obtain ⟨rfl,rfl⟩ := finish
        cases tail with
        | cons copy done =>
          simp [step] at copy
          obtain ⟨rfl,rfl,rfl⟩ := copy
          cases done
          exact ⟨.inl rfl,rfl⟩
  · subst es
    cases run with
    | cons finish rest =>
      simp [step] at finish
      obtain ⟨rfl,rfl⟩ := finish
      cases rest with
      | cons start tail =>
        simp [step] at start
        obtain ⟨rfl,rfl,rfl⟩ := start
        cases tail with
        | cons copy done =>
          simp [step] at copy
          obtain ⟨rfl,rfl,rfl⟩ := copy
          cases done
          exact ⟨.inr rfl,rfl⟩

variable {s t : State V} {xs : List (Change V)}

/-- Movements of unrelated workers are checked on their own. The
    resulting list is exactly the one with the completed worker removed. -/
theorem interleavedJoin (ok : Valid s) (room : s.last + 1 < 2^64)
    (other : s.last+1 ≠ j) (intent : JoinIntent v (xs.flatMap (actions (s.last+1)))) :
    Trace (link s j) xs t ↔
      JoinOrder j v (xs.flatMap (actions (s.last+1))) ∧
      Trace (rollback s j) (xs.flatMap (apart (s.last+1))) t := by
  constructor
  · intro run
    have projected := (projects (commit ok (.launch j room)).1 run).2
    rw [inserted] at projected
    have order := (reconstruct intent (issued (s := view s) projected)).1
    obtain ⟨own,safe⟩ := joinOrder other order
    exact ⟨order,(insertWorker ok room own safe).mp run⟩
  · rintro ⟨order,back⟩
    obtain ⟨own,safe⟩ := joinOrder other order
    exact (insertWorker ok room own safe).mpr back

#print axioms reconstruct
#print axioms interleavedJoin
end Makoto.S1.Cooperative.Lifecycle.Windows.Links
