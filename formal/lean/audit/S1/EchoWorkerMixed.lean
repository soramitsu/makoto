import EchoWorkerPublish

/-! A scheduler may execute other actions between two updates of the
    statistics mutex. Exclude competing operations on that same cell
    and require a fresh id for allocation. Each firing below is the
    existing task semantics, including joins and failed spawns. -/
namespace Makoto.S1.HostLive.StaticFlow.Worker
open Schema Raw Full Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

namespace Other

def apart {Q V F : Type} (cell fresh : Nat) : Tasks.Action Q V F → Prop
  | .intoInner id .. | .withLock id .. | .atomic id .. => cell ≠ id
  | .newCell .. => cell ≠ fresh
  | _ => True

theorem unchanged {Q V F : Type} [DecidableEq V] {m : Tasks.Machine Q V F}
    {s t : Tasks.Pool Q V} {i tag cell : Nat} {a : Tasks.Action Q V F}
    (separate : apart cell s.cells.next a)
    (ran : Tasks.Fire m s i tag a (.running t)) :
    t.cells.read cell = s.cells.read cell := by
  cases ran <;> simp only [apart] at separate <;>
    simp [Tasks.Pool.replaceCell,Tasks.Pool.resume,Tasks.Table.push,Tasks.Table.put,separate]

end Other

inductive Mixed (m : EchoLock.Machine) (model : EchoLock.Model) (p : Schema.Program)
    (b : Budget) (fuel : Nat) (stmt : Stmt) (cell : Nat) :
    EchoLock.Pool → List Record → EchoLock.Pool → Prop where
  | done {s} : Mixed m model p b fuel stmt cell s [] s
  | other {s u t i tag a rs}
      (live : s.tasks.read i = some (.live tag a))
      (apart : Other.apart cell s.cells.next (m.dispatch a))
      (ran : Tasks.Fire m s i tag (m.dispatch a) (.running u))
      (tail : Mixed m model p b fuel stmt cell u rs t) :
      Mixed m model p b fuel stmt cell s rs t
  | publish {s u t i tag a frame k r rs}
      (live : s.tasks.read i = some (.live tag a))
      (issued : m.dispatch a = EchoLock.request model p b fuel stmt frame k)
      (captured : EchoLock.capture p stmt frame = some (report cell r))
      (ran : Tasks.Fire m s i tag (m.dispatch a) (.running u))
      (tail : Mixed m model p b fuel stmt cell u rs t) :
      Mixed m model p b fuel stmt cell s (r::rs) t

variable {m : EchoLock.Machine} {model : EchoLock.Model} {p : Schema.Program}
  {b : Budget} {fuel cell : Nat} {stmt : Stmt} {start finish : EchoLock.Pool}
  {rs : List Record} {old : EchoLock.V}

theorem Mixed.serialize (run : Mixed m model p b fuel stmt cell start rs finish)
    (found : start.cells.read cell = some ⟨.mutex,2,old⟩) :
    Tasks.Reachable m (.running start) (.running finish) ∧
      ∃ value, EchoLock.replay p b fuel old (rs.map (report cell)) = .ok value ∧
        finish.cells.read cell = some ⟨.mutex,2,value⟩ := by
  suffices all : ∀ init : EchoLock.Pool, Tasks.Reachable m (.running init) (.running start) →
      Tasks.Reachable m (.running init) (.running finish) ∧
        ∃ value, EchoLock.replay p b fuel old (rs.map (report cell)) = .ok value ∧
          finish.cells.read cell = some ⟨.mutex,2,value⟩ from all _ .refl
  induction run generalizing old with
  | done => exact fun _ before => ⟨before,old,rfl,found⟩
  | other live apart ran _ ih =>
    exact fun _ before => ih ((Other.unchanged apart ran).trans found) _
      (.step before (.schedule live ran))
  | @publish s u t i tag a frame k r rs live issued captured ran _ ih =>
    intro init before
    have reach := Tasks.Reachable.step before (.schedule live ran)
    rw [issued] at ran
    have recorded := (EchoLock.fire captured found).mp ran
    cases h : EchoLock.run p b fuel (report cell r) old with
    | error why =>
      rw [h] at recorded
      contradiction
    | ok pair =>
      obtain ⟨new,result⟩ := pair
      rw [h] at recorded
      cases recorded
      obtain ⟨path,v,replay,saved⟩ := ih (EchoLock.contents (q := report cell r)) init reach
      refine ⟨path,v,?_,saved⟩
      simp only [EchoLock.replay,List.map_cons,List.foldlM_cons,h,Except.map,bind,Except.bind]
      exact replay

theorem Mixed.exactValue (run : Mixed m model p b fuel stmt cell start rs finish)
    (found : start.cells.read cell = some ⟨.mutex,2,EchoLock.stats 0 0⟩)
    (correct : Exact p) (order : Scheduled p rs)
    (depth : 2 ≤ b.depth) (steps : 26 ≤ b.steps) (time : 26 ≤ fuel) :
    Tasks.Reachable m (.running start) (.running finish) ∧
    finish.cells.read cell = some ⟨.mutex,2,finalValue rs⟩ := by
  obtain ⟨path,v,replay,saved⟩ := run.serialize found
  rw [(correct rs order b fuel depth steps time cell).1] at replay
  cases replay
  exact ⟨path,saved⟩

#print axioms Other.unchanged
#print axioms Mixed.serialize
#print axioms Mixed.exactValue
end Makoto.S1.HostLive.StaticFlow.Worker
