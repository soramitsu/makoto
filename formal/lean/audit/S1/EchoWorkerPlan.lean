import EchoWorkerStream

/-! A schedule selects a live worker and its actual argument store.
    For a selected mutex update the rest of the schedule is required
    only on successful transitions. Existence of a transition and
    agreement with the cumulative counts must be proved separately. -/
namespace Makoto.S1.HostLive.StaticFlow.Worker.Capture
open Schema Raw Full Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {d : Turn.Code} {s t : Store} {m : Calls.State}
    {fd parent : Int} {b : Budget} {base : Meaning} {fuel n u : Nat} {obs : Machine.Obs}
    {w z : IOState obs} {xs : List Int} {rs : List Record}

variable {driver : EchoLock.Machine} {model : EchoLock.Model}
  {cell x y : Nat} {es : List Event} {start : EchoLock.Pool}
  {post : EchoLock.Pool → Prop}

inductive Plan (driver : EchoLock.Machine) (model : EchoLock.Model)
    (p : Schema.Program) (d : Turn.Code) (b : Budget) (fuel cell : Nat)
    (post : EchoLock.Pool → Prop) : EchoLock.Pool → List Event → Prop where
  | done {start : _} : post start → Plan driver model p d b fuel cell post start []
  | other {start : EchoLock.Pool} {mid i tag a es : _}
      (live : start.tasks.read i = some (.live tag a))
      (apart : Other.apart cell start.cells.next (driver.dispatch a))
      (ran : Tasks.Fire driver start i tag (driver.dispatch a) (.running mid))
      (tail : Plan driver model p d b fuel cell post mid es) :
      Plan driver model p d b fuel cell post start es
  | update {start : EchoLock.Pool} {e : Event} {tag a j mark k es : _}
      (live : start.tasks.read e.task = some (.live tag a))
      (issued : driver.dispatch a =
        EchoLock.request model p b fuel d.stmt (EchoLockStep.worker cell j mark e.store) k)
      (tail : ∀ mid, Tasks.Fire driver start e.task tag (driver.dispatch a) (.running mid) →
        Plan driver model p d b fuel cell post mid es) :
      Plan driver model p d b fuel cell post start (e::es)

theorem Plan.perform (plan : Plan driver model p d b fuel cell post start es)
    (site : Turn.Site p d) (positive : 0 < cell)
    (depth : 2 ≤ b.depth) (steps : 26 ≤ b.steps) (time : 26 ≤ fuel)
    (found : start.cells.read cell = some ⟨.mutex,2,tally x y⟩) (le : y ≤ x)
    (funds : Funded (x-y) (es.map Event.record)) (valid : ∀ e ∈ es, Valid e) :
    ∃ finish, post finish ∧
      Mixed driver model p b fuel d.stmt cell start (es.map Event.record) finish := by
  induction plan generalizing x y with
  | done final => exact ⟨_,final,.done⟩
  | other live apart ran _ ih =>
    obtain ⟨finish,final,rest⟩ := ih ((Other.unchanged apart ran).trans found) le funds valid
    exact ⟨_,final,.other live apart ran rest⟩
  | @update start e tag a j mark k es live issued _ ih =>
    obtain ⟨_,_,_,_,shape⟩ := EchoLock.Record.structural site.exit.recorder
    have facts : Posting.Counts e.store e.record := valid e (.head _)
    have captured := (facts.capture site.exit.lock positive j mark).1
    have allowed := List.forall_mem_cons.mp valid
    simp only [List.map_cons,Funded] at funds
    obtain ⟨⟨_,recv,sent,_⟩,bound,tail⟩ := funds
    let next := tally (x + e.record.received.length) (y + e.record.acknowledged.length)
    let mid := EchoLock.publish start e.task tag (EchoLockStep.worker cell j mark e.store) k cell next
    have ran : Tasks.Fire driver start e.task tag (driver.dispatch a) (.running mid) := by
      rw [issued,EchoLock.fire captured found]
      have ok := (EchoLock.Record.changes (q := report cell e.record) shape rfl rfl
        (clipped x) (clipped y) (small recv) (small sent) depth steps time).1
      rw [credit bound le] at ok
      unfold tally
      rw [ok]
      rfl
    have stored : mid.cells.read cell = some ⟨.mutex,2,next⟩ :=
      EchoLock.contents (q := report cell e.record)
    have size : x + e.record.received.length - (y + e.record.acknowledged.length) =
        x - y + e.record.received.length - e.record.acknowledged.length := by omega
    obtain ⟨finish,final,rest⟩ := ih mid ran stored (by omega) (size.symm ▸ tail) allowed.2
    exact ⟨_,final,.publish live issued captured ran rest⟩

theorem Plan.realize (plan : Plan driver model p d b fuel cell post start es)
    (site : Turn.Site p d) (positive : 0 < cell)
    (depth : 2 ≤ b.depth) (steps : 26 ≤ b.steps) (time : 26 ≤ fuel)
    (found : start.cells.read cell = some ⟨.mutex,2,EchoLock.stats 0 0⟩)
    (valid : Ordered p es) :
    ∃ finish, post finish ∧ Tasks.Reachable driver (.running start) (.running finish) ∧
      finish.cells.read cell = some ⟨.mutex,2,finalValue (es.map Event.record)⟩ := by
  obtain ⟨finish,final,trace⟩ := plan.perform (x := 0) (y := 0) site positive depth steps time
    found (by decide) valid.order.funded valid.counts
  exact ⟨finish,final,trace.exactValue found site.exact valid.order depth steps time⟩

#print axioms Plan.perform
#print axioms Plan.realize
end Makoto.S1.HostLive.StaticFlow.Worker.Capture
