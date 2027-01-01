import HostScheduleResultSlots

/-! Scheduling a waiting joiner records the returned payload in the log and
    clears the wake slot. A different draw leaves the joiner in the queue. -/
namespace Makoto.S1.Cooperative.Network.Registry.Simulation.Results
open Schema
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {C V : Type} {cur : Raw.Cursor C} {p : Schema.Program} {b : Raw.Budget}
    {s : Pool V} {R : Nat → V → Prop} {P : Nat → Prop}
    {x : System C V} {a : Answer V} {c : Codes V} {y : Raw.Config C}
    {t u : Table C V} {op : Op} {e : Raw.Event C}

def ReadyValue (j : Thread Unit V) (v : V) :=
  j.status.result = none ∧ j.status.wait = .ready ∧ j.status.wake = some v

def Received (s : Pool V) (j : Thread Unit V) (v : V) :=
  s.current = {j.status with wake := none} ∧
    s.log.head? = some (j.status.id,.data v) ∧ j.status.id ∉ ids s.rest

def Awaiting (s : Pool V) (j : Thread Unit V) :=
  j ∈ s.rest ∧ s.current.id ≠ j.status.id

variable {j : Thread Unit V} {v : V} {q : Pick Unit V}

theorem nextReady (mem : j ∈ s.rest) (ready : ReadyValue j v) :
    ∃ chosen, pick s.seed s.rest = some chosen ∧ chosen.expiry = none := by
  have now : Cooperative.ready j = true := by simp [Cooperative.ready,ready.1,ready.2.1]
  cases hit : pick s.seed s.rest with
  | none =>
    have stuck := ((blockedIff _ _).mp hit j mem).1
    simp [stuck] at now
  | some choice =>
    have legal := (Cooperative.selected _ _ _ hit).2
    cases timer : choice.expiry with
    | none => exact ⟨choice,rfl,timer⟩
    | some t =>
      rw [timer] at legal
      have live : j ∈ s.rest.filter Cooperative.ready := List.mem_filter.mpr ⟨mem,now⟩
      rw [legal.1] at live
      contradiction

theorem receive (clear : s.locks = []) (found : pick s.seed s.rest = some q)
    (fast : q.expiry = none) (ready : ReadyValue q.task v) :
    Received (schedule c s) q.task v ∧ (schedule c s).log =
      (q.task.status.id,.data v) :: s.log := by
  have absent : q.task.status.id ∉ ids (parked s.rest q) := by
    intro mem
    obtain ⟨z,ok,eq⟩ := List.mem_map.mp mem
    have ne := (List.mem_filter.mp ok).2
    simp [eq] at ne
  simp [Received,schedule,clear,found,fast,record,answer,ready.2.2,absent]

theorem keep (clear : s.locks = []) (found : pick s.seed s.rest = some q)
    (fast : q.expiry = none) (mem : j ∈ s.rest) (diff : q.task.status.id ≠ j.status.id) :
    Awaiting (schedule c s) j := by
  have parkedNow : j ∈ parked s.rest q := List.mem_filter.mpr ⟨mem,by simpa using Ne.symm diff⟩
  cases wake : q.task.status.wake <;>
    simp [Awaiting,schedule,clear,found,fast,record,answer,wake,parkedNow,diff]

#print axioms nextReady
#print axioms receive
#print axioms keep
end Makoto.S1.Cooperative.Network.Registry.Simulation.Results
