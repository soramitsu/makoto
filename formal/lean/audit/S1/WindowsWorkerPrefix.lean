import WindowsWorkerInstruction
import HostTypedForkPath
import HostRegistryFuelTransit

/-! Recover the caller path from a live run through the join. The checked
    prefix supplies the active task and fresh IDs. A fault at either site
    would have stopped all later execution, including the join. -/
namespace Makoto.S1.Cooperative.Network.Registry.Simulation.Results.Handover
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget}

private theorem earlier {C V : Type} [DecidableEq V] {cur : Raw.Cursor C}
    {c : Codes V} {x : System C V} {xs : List (Answer V)}
    (live : (run cur p b c x xs).pool.stop = .live) : x.pool.stop = .live := by
  apply Classical.byContradiction
  intro bad
  rw [stopped _ _ _ _ _ _ bad] at live
  contradiction

private theorem paidStep {C V : Type} [DecidableEq V] {cur : Raw.Cursor C}
    {c : Codes V} {x : System C V} {y : Raw.Config C} {a : Answer V}
    (start : x.pool.stop = .live) (atPC : x.stack x.pool.current.id = some y)
    (what : Typed.Fork.kind (command cur p y))
    (live : (tick cur p b c x a).pool.stop = .live) :
    a.localStep.failed = false ∧ x.pool.spent + 1 ≤ b.steps := by
  rw [Typed.Fork.committed start atPC] at live
  exact funded what (Fuel.liveStatus live)

variable {codes : Codes Raw.Full.Value} {x : System Raw.Window Raw.Full.Value}
    {first last : Raw.Config Raw.Window} {fork join : Answer Raw.Full.Value}
    {xs : List (Answer Raw.Full.Value)} {bs : List UInt8} {depth entry fid : Nat}

theorem livePath (checked : Registry.check bs depth entry = some p)
    (seed : Seed) (early : List (Answer Raw.Full.Value))
    (arrived : run Raw.machine p b codes (initial Raw.machine p entry seed) early = x)
    (clear : x.pool.locks = []) (solo : x.pool.rest = [])
    (atFork : x.stack x.pool.current.id = some first)
    (op : command Raw.machine p first = .spawn fid) (grant : fork.allocation = true)
    (steps : Typed.Fork.LocalSteps Raw.machine p b codes (tick Raw.machine p b codes x fork) xs)
    (atJoin : (Typed.Fork.beforeJoin p b codes x fork xs).stack x.pool.current.id = some last)
    (what : command Raw.machine p last = .sync .TaskJoin)
    (handle : join.arg = x.pool.next)
    (live : (run Raw.machine p b codes x (fork :: (xs ++ [join]))).pool.stop = .live) :
    Typed.Fork.Path p b codes x first last fork join xs := by
  have start := earlier live
  have valid := (registry (cur := Raw.machine) (b := b) (c := codes) checked seed early
    (by rw [arrived]; exact start)).1.1
  rw [arrived] at valid
  obtain ⟨parent,_,pos,fresh,_⟩ := head.mp valid
  have high : 1 < x.pool.next := Nat.lt_of_le_of_lt pos fresh
  change (run Raw.machine p b codes (tick Raw.machine p b codes x fork)
    (xs ++ [join])).pool.stop = .live at live
  obtain ⟨paid,room⟩ := paidStep start atFork (.inl ⟨fid,op⟩) (earlier live)
  have yes := Typed.Fork.alone (codes := codes) start atFork op paid room clear solo
    parent fresh high
  rw [if_pos grant] at yes
  obtain ⟨pending,who,_⟩ := Typed.Fork.through yes.1 steps
  let y := Typed.Fork.beforeJoin p b codes x fork xs
  have same : y.pool.current = x.pool.current := by
    refine who.trans ?_
    rw [(Typed.Fork.forked (codes := codes) start atFork op paid room).1]
    simp [spawn,save,answer,grant,solo,liveOthers]
  have hit : y.stack y.pool.current.id = some last := by rw [same]; exact atJoin
  have joined : (tick Raw.machine p b codes y join).pool.stop = .live := by
    simpa only [run,List.foldl_append,List.foldl_cons,List.foldl_nil] using live
  obtain ⟨ok,fits⟩ := paidStep pending.1 hit (.inr what) joined
  exact ⟨start,atFork,paid,room,clear,solo,parent,fresh,high,grant,steps,atJoin,what,ok,fits,handle⟩

#print axioms livePath
end Makoto.S1.Cooperative.Network.Registry.Simulation.Results.Handover
