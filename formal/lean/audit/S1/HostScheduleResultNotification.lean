import HostScheduleResultProgress

/-! The same two task decisions that record the finished worker also
    explain the value delivered to a pending join by the cooperative tick. -/
namespace Makoto.S1.Cooperative.Network.Registry.Simulation.Results
open Schema
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {C V : Type} {cur : Raw.Cursor C} {p : Schema.Program} {b : Raw.Budget}
    {s : Pool V} {R : Nat → V → Prop} {P : Nat → Prop}
    {x : System C V} {a : Answer V} {c : Codes V} {y : Raw.Config C}
    {t u : Table C V} {op : Op} {e : Raw.Event C}

variable {j : Thread Unit V} [DecidableEq V]

def Notified (out : Pool V) (before : List (Nat × Reply V)) (j : Thread Unit V) (v : V) :=
  (Received out (offering j v) v ∧ out.log = (j.status.id,.data v) :: before) ∨
    Awaiting out (offering j v)

theorem commitWake (valid : Backed x) (worker : x.pool.current.id ≠ 1)
    (clear : x.pool.locks = []) (found : waitingFor x.pool = some j)
    (openTask : j.status.result = none) (now : x.pool.stop = .live)
    (done : e.status = .returned) :
    let z := commit cur p c x a op e
    z.pool.stop = .live ∧ Notified z.pool x.pool.log j a.value := by
  let base := {x.pool with spent := e.state.ticks}
  have result := wakeProgress (s := base) (P := fun i => (x.stack i).isSome)
    valid worker clear found openTask now c a.value
  simp only [commit,done,transit]
  exact result

theorem returnStep (same : Accurate x t) (ok : Ready cur p x)
    (worker : x.pool.current.id ≠ 1) (clear : x.pool.locks = [])
    (found : waitingFor x.pool = some j) (openTask : j.status.result = none)
    (now : x.pool.stop = .live) (seen : x.stack x.pool.current.id = some y)
    (done : (event cur p b x.pool a y).status = .returned) :
    let z := tick cur p b c x a
    z.pool.stop = .live ∧ Notified z.pool x.pool.log j a.value ∧
    ∃ u, Steps (model cur p b) 2 t u ∧ Accurate z u ∧ Recorded u x.pool.current.id a.value := by
  let m : Model C V := model cur p b
  let i := x.pool.current.id
  let mid := told t i y (request x.pool a)
  let e := event cur p b x.pool a y
  have step : Tasks.Step m (.running t) (.running mid) :=
    supply (cur := cur) (p := p) (b := b) m _ _ (visible same.1 seen) rfl
  have finished : Tasks.Fire m mid i 0 (enact cur p (command cur p y) a.value e)
      (.running (Simulation.finished mid i a.value)) := by
    change e.status = .returned at done
    simp only [enact,done]
    exact .finish worker
  have move : Tasks.Step m (.running mid) (.running (Simulation.finished mid i a.value)) :=
    .schedule (engaged _ _ _) finished
  have proof := commitWake (cur := cur) (p := p) (c := c) (op := command cur p y)
    (a := a) ok.1 worker clear found openTask now done
  have no : (commit cur p c x a (command cur p y) e).pool.next = x.pool.next := by
    change e.status = .returned at done
    simp only [commit,done,transit,finishCursor]
  simp only [tick,now,seen]
  exact ⟨proof.1,proof.2,_,.step step (.step move (.done _)),
    after same ok.1 finished (finishedTable same.1 _ _ done no),returnedValue finished done⟩

#print axioms commitWake
#print axioms returnStep
end Makoto.S1.Cooperative.Network.Registry.Simulation.Results
