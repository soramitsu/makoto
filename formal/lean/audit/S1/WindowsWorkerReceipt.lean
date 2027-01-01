import WindowsWorkerPrefix
import HostLockDiagnosis

/-! When the caller starts alone, a successful join identifies the only
    worker it could reach. An absent handle or a held caller lock would
    invalidate the switch. A refused spawn leaves the queue empty. -/
namespace Makoto.S1.Cooperative.Network.Registry.Simulation.Results.Handover
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget}
section
variable {C V : Type} [DecidableEq V] {cur : Raw.Cursor C}
    {c : Codes V} {x : System C V} {y : Raw.Config C} {a : Answer V}

/-- Local steps preserve the parent, its locks and the entire queue,
    including when no task was launched. -/
private theorem sameQueue {xs : List (Answer V)}
    (steps : Typed.Fork.LocalSteps cur p b c x xs) :
    let z := run cur p b c x xs
    z.pool.current = x.pool.current ∧ z.pool.locks = x.pool.locks ∧ z.pool.rest = x.pool.rest := by
  induction xs generalizing x with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons h t ih =>
    obtain ⟨who,locks,queue⟩ := ih steps.2
    obtain ⟨cfg,slot,op,status⟩ := steps.1
    refine ⟨who.trans ?_,locks.trans ?_,queue.trans ?_⟩ <;> cases live : x.pool.stop <;> try rfl
    all_goals
      first
      | rw [Typed.Fork.committed live slot,op]; simp [commit,status,transit,effect]
      | simp only [tick,live]

private theorem startedStep (live : (tick cur p b c x a).pool.stop = .live) :
    x.pool.stop = .live := by
  cases h : x.pool.stop <;> simp [tick,h] at live ⊢

private theorem target (atPC : x.stack x.pool.current.id = some y)
    (what : command cur p y = .sync .TaskJoin)
    (live : (tick cur p b c x a).pool.stop = .live) :
    x.pool.locks = [] ∧ ∃ t ∈ x.pool.rest, t.status.id = a.arg := by
  have start := startedStep live
  rw [Typed.Fork.committed start atPC] at live
  have kind : Typed.Fork.kind (command cur p y) := .inr what
  obtain ⟨paid,room⟩ := funded (b := b) (s := x.pool) (a := a) kind (Fuel.liveStatus live)
  obtain ⟨_,issued⟩ := Typed.Fork.issued kind paid room
  rw [what] at issued
  change (Typed.Fork.event cur p b x.pool y a).status = .switched ∧
    (Typed.Fork.event cur p b x.pool y a).mark = .yield at issued
  let s := {x.pool with spent := (Typed.Fork.event cur p b x.pool y a).state.ticks}
  simp only [commit,issued.1,issued.2,what] at live
  change (switchOut c (effect c s a (.sync .TaskJoin))).stop = .live at live
  have good := mt (LockStack.changedInvalid (c := c) (s := s) (a := a)
    (op := .sync .TaskJoin) start).mpr (by simp [live])
  change ¬ (x.pool.rest.find? (fun t => t.status.id == a.arg) = none ∨ x.pool.locks ≠ []) at good
  refine ⟨Classical.byContradiction (fun bad => good (.inr bad)),?_⟩
  cases found : x.pool.rest.find? (fun t => t.status.id == a.arg) with
  | none => exact False.elim (good (.inl found))
  | some t => exact ⟨t,List.mem_of_find?_eq_some found,by simpa using List.find?_some found⟩
end

variable {codes : Codes Raw.Full.Value} {x : System Raw.Window Raw.Full.Value}
    {first last : Raw.Config Raw.Window} {fork join : Answer Raw.Full.Value}
    {xs : List (Answer Raw.Full.Value)} {bs : List UInt8} {depth entry fid : Nat}

theorem observedPath (checked : Registry.check bs depth entry = some p)
    (seed : Seed) (early : List (Answer Raw.Full.Value))
    (arrived : run Raw.machine p b codes (initial Raw.machine p entry seed) early = x)
    (solo : x.pool.rest = [])
    (atFork : x.stack x.pool.current.id = some first)
    (op : command Raw.machine p first = .spawn fid)
    (steps : Typed.Fork.LocalSteps Raw.machine p b codes (tick Raw.machine p b codes x fork) xs)
    (atJoin : (Typed.Fork.beforeJoin p b codes x fork xs).stack x.pool.current.id = some last)
    (what : command Raw.machine p last = .sync .TaskJoin)
    (live : (run Raw.machine p b codes x (fork :: (xs ++ [join]))).pool.stop = .live) :
    Typed.Fork.Path p b codes x first last fork join xs := by
  let y := Typed.Fork.beforeJoin p b codes x fork xs
  have joined : (tick Raw.machine p b codes y join).pool.stop = .live := by
    simpa only [run,List.foldl_append,List.foldl_cons,List.foldl_nil] using live
  have launched : (tick Raw.machine p b codes x fork).pool.stop = .live := by
    have h := startedStep joined
    apply Classical.byContradiction
    intro bad
    change (run Raw.machine p b codes (tick Raw.machine p b codes x fork) xs).pool.stop = .live at h
    rw [stopped _ _ _ _ _ _ bad] at h
    contradiction
  have start := startedStep launched
  rw [Typed.Fork.committed start atFork] at launched
  obtain ⟨paid,room⟩ := funded (b := b) (s := x.pool) (a := fork) (cur := Raw.machine) (p := p)
    (y := first) (.inl ⟨fid,op⟩) (Fuel.liveStatus launched)
  obtain ⟨who,locks,queue⟩ := sameQueue steps
  rw [(Typed.Fork.forked (codes := codes) start atFork op paid room).1] at who locks queue
  have same : y.pool.current = x.pool.current := by
    exact who.trans (by cases fork.allocation <;> simp [spawn,save,answer,solo,liveOthers])
  have hit : y.stack y.pool.current.id = some last := by rw [same]; exact atJoin
  obtain ⟨free,t,mem,id⟩ := target hit what joined
  change y.pool.rest = _ at queue
  rw [queue] at mem
  cases grant : fork.allocation with
  | false => simp [spawn,grant,answer,solo] at mem
  | true =>
    simp [spawn,grant,answer,solo,save,liveOthers] at mem
    subst t
    have clear : x.pool.locks = [] := by
      simp [spawn,grant,answer,solo,save,liveOthers] at locks
      exact locks.symm.trans free
    exact livePath checked seed early arrived clear solo atFork op grant steps atJoin what id.symm live

#print axioms observedPath
end Makoto.S1.Cooperative.Network.Registry.Simulation.Results.Handover
