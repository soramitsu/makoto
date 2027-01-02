import WindowsLaunchTape

/-! Clock readings can change the scheduler log and the wake deadline.
    A switched singleton still has exactly one successor. Identify it
    with the concrete timed step, including an accepted future sleep. -/
namespace Makoto.S1.Cooperative.Network.Typed.LaunchTape.Timed
open Schema HostLive Clock
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {C : Type} {obs : Machine.Obs} {cur : Raw.Cursor C}
    {p : Schema.Program} {b : Raw.Budget}
    {m : Machine.Memory obs} {d : Machine.Change obs} {q : Raw.Config C}
    {r : Reading} {codes : Codes Raw.Full.Value} {t : Meter}

private theorem oneSaved (u : Pool Raw.Full.Value) (empty : u.rest = []) :
    (Explore.schedules codes (save u u.current)).length = 1 := by
  have alone : (save u u.current).rest = [⟨u.current,()⟩] := by
    simp [save,empty]
  unfold Explore.schedules
  split
  · rfl
  rw [alone]
  cases h : ready (Thread.mk u.current ()) <;> simp [h]

theorem oneSleep (ticks : Nat) (a : Answer Raw.Full.Value) (rel : Bool) :
    (Explore.moves codes (t.pool 0 ticks) a (.sleep rel) .switched .yield).length = 1 := by
  rw [Explore.moves]
  conv =>
    lhs
    arg 1
    arg 2
    change block (t.pool 0 ticks) (Cooperative.sleep codes t.now a.arg rel (t.pool 0 ticks).current)
  cases Cooperative.sleep codes t.now a.arg rel (t.pool 0 ticks).current with
  | mk z reply =>
    cases reply with
    | none => exact oneSaved (block (t.pool 0 ticks) (z,none)) rfl
    | some v => exact oneSaved (block (t.pool 0 ticks) (z,some v)) rfl

private theorem count (v : Raw.Full.Value) (fact : Valid cur p q m d r)
    (alone : d.advice.moreTasks = false) :
    let x := r.issue (encode v d.advice)
    let e := Raw.step cur p b {d.advice with switches := switches r.op} q
    (Explore.successors cur p b codes (single 0 t q) x).length =
      (Explore.moves codes (t.pool 0 e.state.ticks) x r.op e.status e.mark).length := by
  intro x e
  have same : advise (single 0 t q).pool x r.op =
      {d.advice with switches := switches r.op} := by
    have issued : x.localStep = d.advice := by cases r <;> rfl
    simp only [advise,issued]
    rw [alone]
    rfl
  let op := command cur p q
  let step := Raw.step cur p b (advise (single 0 t q).pool x op) q
  change (Explore.commits cur p codes (single 0 t q) x op step).length = _
  unfold step op
  rw [fact.cmd,same,Explore.commits,List.length_map]
  rfl

private theorem unique {x : Answer Raw.Full.Value} {s : System C Raw.Full.Value}
    (tickEq : tick cur p b codes (single 0 t q) x = s)
    (only : (Explore.successors cur p b codes (single 0 t q) x).length = 1) :
    Explore.successors cur p b codes (single 0 t q) x = [Explore.hide s] := by
  have h := Explore.tick_mem cur p b codes (single 0 t q) x
  rw [tickEq] at h
  change Explore.hide s ∈ Explore.successors cur p b codes (single 0 t q) x at h
  obtain ⟨w,eq⟩ := List.length_eq_one_iff.mp only
  rw [eq] at h ⊢
  rw [List.mem_singleton.mp h]

theorem running (idle : Raw.Full.Value)
    (fact : Valid cur p q m d r) (alone : d.advice.moreTasks = false)
    (quiet : d.advice.switches = false) (free : Raw.Full.spent cur b q = false)
    (accept : r.accept codes t.now = true)
    (status : (Raw.step cur p b d.advice q).status = .running) :
    Explore.successors cur p b codes (single 0 t q) (r.issue (encode idle d.advice)) =
      [single 0 (t.advance r) (Raw.step cur p b d.advice q).state] := by
  refine unique (Clock.running 0 idle fact alone quiet free accept status) ?_
  rw [count idle fact alone]
  have same : {d.advice with switches := false} = d.advice := by rw [← quiet]
  cases r with
  | other | steady =>
    simp only [Reading.op,switches,same,status]
    rfl
  | sleep rel delay z =>
    simp only [Reading.op,switches,fact.switch (by simp) free]
    exact oneSleep _ _ _

theorem returned (v : Raw.Full.Value)
    (fact : Valid cur p q m d r) (alone : d.advice.moreTasks = false)
    (quiet : d.advice.switches = false) (val : d.result = some v)
    (status : (Raw.step cur p b d.advice q).status = .returned) :
    r = .other ∧ Explore.successors cur p b codes (single 0 t q) (r.issue (encode v d.advice)) =
      [terminal 0 t v (Raw.step cur p b d.advice q).state.ticks] := by
  obtain ⟨other,done⟩ := Clock.returned (codes := codes) (t := t) 0 v fact alone quiet val status
  refine ⟨other,unique done ?_⟩
  rw [count v fact alone]
  have same : {d.advice with switches := false} = d.advice := by rw [← quiet]
  simp only [other,Reading.op,switches,same,status]
  rfl

#print axioms oneSleep
#print axioms running
#print axioms returned
end Makoto.S1.Cooperative.Network.Typed.LaunchTape.Timed
