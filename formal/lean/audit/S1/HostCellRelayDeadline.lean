import HostCellRelayCounter

/-! Explain two selected refusals at the actual Core cursors. There
    is no claim that every refusal exhausts the step budget. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Budget
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open Mutex (Start Table)
open WorkerTurn (Config Mem)
open HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b d : Raw.Budget} {n : Nat}
    {k : List (Raw.Frame Raw.Window)} {w q : Start} {a u : Table} {z : Config}

theorem sameStart (w : Start) (depth : b.depth = d.depth) (tape : HostLive.Machine.Tape emptyObs) :
    Continuous.beginWorker b w tape = Continuous.beginWorker d w tape := by
  simp only [Continuous.beginWorker,depth]

theorem first {origin child : Start} {body : EchoStart.Body} {tape : HostLive.Machine.Tape emptyObs}
    (launch : Child.Dispatch p f body origin d cells 1 0 child w)
    (low : b.steps ≤ 1)
    (read : a.tasks.read 2 = some (.live 14 (Continuous.beginWorker b w tape))) :
    TimedOut p f b w.ctrl (Continuous.beginWorker b w tape).data.host 0 ∧
    Schedule.Refused p b a ∧
    ∀ out, Choices.Chosen (Schedule.mixed p b) a 2 out ↔ out = .fault .invalid := by
  have blocked := start launch low tape
  let initial := Continuous.beginWorker b w tape
  have stop : spent Raw.machine b initial.ctrl = true := blocked.spentAt
  have absent : Continuous.locate p b initial = none := by
    cases lookup : p.fns[7]? <;> simp [Continuous.locate,lookup,Continuous.find,stop,guard]
  have miss : Continuous.Rounds.next p b a = none := by
    simp only [Continuous.Rounds.next,read,Option.bind_eq_bind,Option.bind_some]
    rw [absent]; rfl
  have mutex : initial.aux 1 = some (.shared (.mutex 1)) := by
    change w.aux 1 = _
    rw [launch.held.2]; rfl
  have dispatch : (Schedule.mixed p b).dispatch initial = .fault .invalid := by
    simp [Schedule.mixed,mutex,Continuous.Rounds.action,absent]
  refine ⟨blocked,⟨⟨initial,read⟩,miss⟩,?_⟩
  intro out
  rw [Continuous.Rounds.selected read dispatch]
  constructor
  · intro fire; cases fire; rfl
  · rintro rfl; exact .fault

theorem last (ready : Guarded p f k cells w) (registered : Schedule.Payloads a)
    (live : a.tasks.read 2 = some (.live 14 w))
    (found : Continuous.locate p d w = some (.add n))
    (ok : Continuous.Rounds.next p d a = some u)
    (after : u.tasks.read 2 = some (.live 14 q))
    (closed : Continuous.endAt p d q = some z) (depth : b.depth = d.depth)
    (short : b.steps = q.ctrl.ticks+6) :
    Continuous.Rounds.next p b a = some u ∧
    (∀ out, Choices.Chosen (Schedule.mixed p b) a 2 out ↔ out = .running u) ∧
    Schedule.Refused p b u ∧
    (∀ out, Choices.Chosen (Schedule.mixed p b) u 2 out ↔ out = .fault .invalid) ∧
    ∃ c m, Tail p f b q c m ∧ c.live.fid = 14 ∧ c.saved = [] ∧ c.ticks = b.steps ∧
      TimedOut p f b c m (Raw.Full.place Raw.machine c.live.stack) := by
  have step := sameCounter live found ok after depth (by omega)
  have failed : Continuous.Rounds.next p b u = none := by
    rw [nextAt closed depth after,if_neg (by omega)]
  obtain ⟨_,g,c,m,tail,rest⟩ := oneShort closed depth short
  cases Option.some.inj (tail.lookup.symm.trans ready.lookup)
  rcases turn ready live step with ⟨_,now,keep⟩|⟨done,_⟩
  · cases Option.some.inj (now.symm.trans after)
    have valid := registered.after ready live step
    exact ⟨step,Schedule.worker ready live step,⟨⟨q,after⟩,failed⟩,
      valid.refused keep after failed,c,m,tail,rest⟩
  cases Option.some.inj (after.symm.trans done)

theorem enough (live : a.tasks.read 2 = some (.live 14 w))
    (found : Continuous.locate p d w = some (.add n))
    (ok : Continuous.Rounds.next p d a = some u)
    (after : u.tasks.read 2 = some (.live 14 q))
    (closed : Continuous.endAt p d q = some z) (depth : b.depth = d.depth)
    (paid : q.ctrl.ticks+7 ≤ b.steps) : Schedule.Completed p b a := by
  have step := sameCounter live found ok after depth (by omega)
  refine ⟨2,{u with tasks := u.tasks.put 2 (some (.done 14 Raw.Full.unit))},?_,rfl⟩
  rw [Continuous.Rounds.trace,step,Option.bind_some,Continuous.Rounds.trace,
    nextAt closed depth after,if_pos paid]; rfl

#print axioms sameStart
#print axioms first
#print axioms last
#print axioms enough
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay.Budget
