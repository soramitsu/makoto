import EchoWakeSteps

/-! A failed comparison must leave either a notification, a stored
    permit, or a worker that can still post. This remains true while
    the parent is suspended and while any other worker retires. -/

namespace Makoto.S1.EchoWake
open Schema Tasks Raw.Full EchoCounter
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {d : Context} {s r : Scene} {z : Stage} {u : ServicePool}
  {f : Site → Stmt} {i tag : Nat} {q : Frame}

theorem beside {v : ServicePool} (workers : Worker u)
    (same : ∀ i, i ≠ mainId → v.tasks.read i = u.tasks.read i) : Worker v := by
  obtain ⟨i,t,q,ne,live,ok⟩ := workers
  exact ⟨i,t,q,ne,(same i ne).trans live,ok⟩

theorem activeAfterRetire (workers : Worker u)
    (done : u.tasks.read i = some (.live tag .done)) : Worker (retire u i tag) := by
  obtain ⟨l,t,q,ne,live,ok⟩ := workers
  have diff : l ≠ i := by
    intro eq
    subst l
    rw [done] at live
    cases live
    simp at ok
  exact ⟨l,t,q,ne,by simpa [retire,Table.put,diff] using live,ok⟩

theorem invariant (ok : Valid d f) (start : Safe d s) (step : Move d s r) : Safe d r := by
  refine ⟨preserves start.1 step,?_⟩
  have owed := start.2
  cases step with
  | @load u b x read =>
    cases b
    · exact fun stale => beside (outstanding ok start.1 read stale) (by
        intro i ne; simp [loaded,after,Pool.resume,Pool.replaceCell,Table.put,ne])
    · exact fun impossible => False.elim impossible
  | @test u v b =>
    cases b
    · by_cases stop : checkLoad d.entry d.limit v = true
      · simp [decideAt,stop,needs]
      · exact fun _ => beside (owed (Bool.eq_false_iff.mpr stop)) (by
          intro i ne; simp [parent,Pool.resume,Table.put,ne])
    · simp only [decideAt]
      split <;> exact fun impossible => False.elim impossible
  | consume | wake => exact fun impossible => False.elim impossible
  | block => exact owed
  | @serve u z i t x ne live found => exact fun _ => ⟨i,t,.notify,ne,continued,.inr rfl⟩
  | @signal u z i t ne live => cases z <;> exact fun impossible => False.elim impossible
  | finish _ done => exact fun wait => activeAfterRetire (owed wait) done

theorem canWake (ok : Valid d f) (safe : Safe d ⟨u,.waiting⟩) :
    (∃ v, Move d ⟨u,.waiting⟩ ⟨v,.woken false⟩) ∨
    ∃ v w, Move d ⟨u,.waiting⟩ ⟨v,.waiting⟩ ∧ Move d ⟨v,.waiting⟩ ⟨w,.woken false⟩ := by
  obtain ⟨i,t,q,ne,live,kind⟩ := safe.2 trivial
  rcases kind with rfl | rfl
  · obtain ⟨x,found⟩ := counter ok safe.1
    exact .inr ⟨served d u i t x,_,.serve ne live found,.signal ne continued⟩
  · exact .inl ⟨_,.signal ne live⟩

def Ending (s : Scene) :=
  ∃ b, s.stage = .stop b

theorem progress (ok : Valid d f) (safe : Safe d s) : Ending s ∨ ∃ r, Move d s r := by
  obtain ⟨u,z⟩ := s
  cases z with
  | load =>
    obtain ⟨x,found⟩ := counter ok safe.1
    exact .inr ⟨_,.load found⟩
  | test => exact .inr ⟨_,.test⟩
  | park b =>
    cases b
    · exact .inr ⟨_,.block⟩
    · exact .inr ⟨_,.consume⟩
  | waiting =>
    rcases canWake ok safe with ⟨v,step⟩ | ⟨v,_,step,_⟩ <;> exact .inr ⟨_,step⟩
  | woken => exact .inr ⟨_,.wake⟩
  | stop => exact .inl ⟨_,rfl⟩

theorem returns (ok : Valid d f) (safe : Safe d s) (stop : Ending s) :
    Complete d.entry d.limit d.id d.cell f s.pool ∧
      Step d.machine (.running s.pool) (.exit (number 0 .U8)) := by
  obtain ⟨b,eq⟩ := stop
  have live := safe.1.2
  rw [eq] at live
  exact ⟨atStop ok.1 ok.2.1 ok.2.2 safe.1.1 ⟨_,live⟩,.schedule live (.exit rfl)⟩

#print axioms invariant
#print axioms canWake
#print axioms progress
end Makoto.S1.EchoWake
