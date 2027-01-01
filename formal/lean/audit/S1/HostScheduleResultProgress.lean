import HostScheduleResultJoiner

/-! A pending join supplies a runnable task even if every other continuation is
    blocked. A live worker finish recovers the lock and entry conditions. -/
namespace Makoto.S1.Cooperative.Network.Registry.Simulation.Results
open Schema
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {C V : Type} {cur : Raw.Cursor C} {p : Schema.Program} {b : Raw.Budget}
    {s : Pool V} {R : Nat → V → Prop} {P : Nat → Prop}
    {x : System C V} {a : Answer V} {c : Codes V} {y : Raw.Config C}
    {t u : Table C V} {op : Op} {e : Raw.Event C}

variable {j : Thread Unit V} {v : V}

theorem scheduledLive (live : (schedule c s).stop = .live) : s.locks = [] := by
  cases clear : s.locks with
  | nil => rfl
  | cons => simp [schedule,clear,invalid] at live

theorem returnedWake (valid : Valid P s) (found : waitingFor s = some j)
    (openTask : j.status.result = none) (live : (finish c s v).stop = .live) :
    ((Received (finish c s v) (offering j v) v ∧
      (finish c s v).log = (j.status.id,.data v) :: s.log) ∨
      Awaiting (finish c s v) (offering j v)) := by
  have worker : s.current.id ≠ 1 := by
    intro eq
    simp [finish,eq] at live
  unfold waitingFor at found
  simp only [finish,if_neg worker,found] at live
  have clear := scheduledLive live
  exact (blockedJoin valid worker clear found openTask v).2.2

theorem wakeProgress (valid : Valid P s) (worker : s.current.id ≠ 1)
    (clear : s.locks = []) (found : waitingFor s = some j)
    (openTask : j.status.result = none) (now : s.stop = .live) (c : Codes V) (v : V) :
    (finish c s v).stop = .live ∧
    ((Received (finish c s v) (offering j v) v ∧
      (finish c s v).log = (j.status.id,.data v) :: s.log) ∨
      Awaiting (finish c s v) (offering j v)) := by
  refine ⟨?_,(blockedJoin valid worker clear found openTask v).2.2⟩
  unfold waitingFor at found
  let f := fun (m : Meta V) => m.woken v
  let next := replace s j.status.id f
  have member : offering j v ∈ next.rest :=
    List.mem_map.mpr ⟨j,List.mem_of_find?_eq_some found,by simp [offering,f]⟩
  have fresh : ReadyValue (offering j v) v := ⟨openTask,rfl,rfl⟩
  obtain ⟨q,selected,wakes⟩ := nextReady (s := next) member fresh
  simp only [finish,if_neg worker,found]
  change (schedule c next).stop = .live
  have free : next.locks = [] := clear
  have ok : next.stop = .live := now
  cases reply : q.task.status.wake <;>
    simp [schedule,free,selected,wakes,reply,record,answer,ok]

#print axioms scheduledLive
#print axioms returnedWake
#print axioms wakeProgress
end Makoto.S1.Cooperative.Network.Registry.Simulation.Results
