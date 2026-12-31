import HostScheduleAction

/-! Each live cooperative transition has two actual Tasks steps
    at the selected index, first the data reply and then dispatch.
    Scheduling remains unrestricted on the relational side. -/
namespace Makoto.S1.Cooperative.Network.Registry.Simulation
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

variable {C V : Type} {cur : Raw.Cursor C} {p : Program} {b : Raw.Budget}
    {x : System C V} {a : Answer V} {c : Codes V} {y : Raw.Config C}
variable {t : Table C V} {op : Op} {e : Raw.Event C} {s : Pool V}

variable [DecidableEq V]

theorem supply (m : Model C V) (i : Nat) (r : Signal V)
    (active : t.tasks.read i = some (.live 0 ⟨y,none⟩))
    (fixed : m = model cur p b) :
    Tasks.Step m (.running t) (.running (told t i y r)) := by
  subst m
  apply Tasks.Step.schedule active
  exact Tasks.Fire.host (x := Sum.inl r) rfl

theorem pair (same : Matches x t) (good : Closed p)
    (ok : Ready cur p x) (active : x.pool.stop = .live)
    (live : (tick cur p b c x a).pool.stop = .live) :
    let m : Model C V := model cur p b
    ∃ mid u, Tasks.Step m (.running t) (.running mid) ∧
      Tasks.Step m (.running mid) (.running u) ∧ Matches (tick cur p b c x a) u := by
  obtain ⟨q,seen,checked⟩ := ok.2.2.1
  have visibleSlot := visible same seen
  let m : Model C V := model cur p b
  let r := request x.pool a
  let mid := told t x.pool.current.id q r
  have firstStep : Tasks.Step m (.running t) (.running mid) :=
    supply (cur := cur) (p := p) (b := b) m _ _ visibleSlot rfl
  have live' : (commit cur p c x a (command cur p q) (event cur p b x.pool a q)).pool.stop =
      .live := by simpa only [tick,active,seen,event] using live
  have target := (advancing (b := b) (a := a.localStep) good checked).2
  obtain ⟨u,move,matchEnd⟩ := action (y := q) m same r (head.mp ok.1).2.2.2.1 target live'
  refine ⟨mid,u,firstStep,Tasks.Step.schedule (engaged _ _ _) ?_,?_⟩
  · exact move
  · simp only [tick,active,seen]
    exact matchEnd

inductive Steps (m : Model C V) : Nat → Table C V → Table C V → Prop where
  | done (t : Table C V) : Steps m 0 t t
  | step {n : Nat} {t u v : Table C V} : Tasks.Step m (.running t) (.running u) → Steps m n u v → Steps m (n+1) t v

theorem path {n : Nat} {m : Model C V} {u : Table C V} (steps : Steps m n t u) :
    Tasks.Reachable m (.running t) (.running u) := by
  suffices ∀ w, Tasks.Reachable m w (.running t) → Tasks.Reachable m w (.running u) from
    this _ .refl
  induction steps with
  | done => exact fun _ h => h
  | step firstStep _ ih => exact fun _ h => ih _ (.step h firstStep)

theorem trace (same : Matches x t) (good : Closed p)
    (ok : Ready cur p x) (xs : List (Answer V))
    (live : (run cur p b c x xs).pool.stop = .live) :
    ∃ u, Steps (model cur p b) (2*xs.length) t u ∧ Matches (run cur p b c x xs) u := by
  induction xs generalizing x t with
  | nil => exact ⟨t,.done t,same⟩
  | cons a xs ih =>
    have active : x.pool.stop = .live := by
      apply Classical.byContradiction
      intro bad
      rw [stopped _ _ _ _ _ _ bad] at live
      contradiction
    change (run cur p b c (tick cur p b c x a) xs).pool.stop = .live at live
    have next : (tick cur p b c x a).pool.stop = .live := by
      apply Classical.byContradiction
      intro bad
      rw [stopped _ _ _ _ _ _ bad] at live
      contradiction
    obtain ⟨mid,u,one,two,join⟩ := pair same good ok active next
    obtain ⟨born,track⟩ := tracking (b := b) (c := c) good ok.2.1 a
    have backed := tickBacked ok.1 born next
    have readyNext : Ready cur p (tick cur p b c x a) := by
      obtain ⟨v,found⟩ := current backed
      refine ⟨backed,track,⟨v,found,track _ _ found⟩,?_⟩
      intro thread mem unfinished
      obtain ⟨ne,v,hit⟩ := waiting backed thread mem unfinished
      exact ⟨ne,v,hit,track _ _ hit⟩
    obtain ⟨v,steps,matched⟩ := ih join readyNext live
    rw [List.length_cons,Nat.mul_add,Nat.mul_one]
    exact ⟨v,.step one (.step two steps),matched⟩

#print axioms supply
#print axioms pair
#print axioms path
#print axioms trace
end Makoto.S1.Cooperative.Network.Registry.Simulation
