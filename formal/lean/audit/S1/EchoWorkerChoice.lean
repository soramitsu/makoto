import EchoWorkerPlan
import TaskChoiceReady

/-! Instantiate the selected-task semantics with the actual under-lock
    worker callback. Only dispatch and input facts are provided. All
    intermediate pools come from the concrete scheduler, including the
    state passed to the remainder of the script. -/
namespace Makoto.S1.HostLive.StaticFlow.Worker.Capture
open Schema Raw Full Goal Tasks.Selection
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def answer (e : Event) (x y : Nat) : Choice EchoLock.V :=
  {lock := some (fun _ => false,
    tally (x + e.record.received.length) (y + e.record.acknowledged.length),Full.unit)}

inductive Script (driver : EchoLock.Machine) (model : EchoLock.Model) (p : Schema.Program)
    (d : Turn.Code) (b : Budget) (fuel cell : Nat) :
    EchoLock.Pool → Nat → Nat → List Event → List (Tasks.Selection.Input EchoLock.V) → EchoLock.Pool → Prop where
  | done {r x y} : Script driver model p d b fuel cell r x y [] [] r
  | other {r : EchoLock.Pool} {x y es xs finish i tag a c : _}
      (live : r.tasks.read i = some (.live tag a))
      (apart : Other.apart cell r.cells.next (driver.dispatch a))
      (ready : Tasks.Selection.Ready r i c (driver.dispatch a))
      (tail : Script driver model p d b fuel cell (Tasks.Selection.after driver r i c) x y es xs finish) :
      Script driver model p d b fuel cell r x y es ((i,c)::xs) finish
  | update {r : EchoLock.Pool} {e : Event} {x y es xs finish tag a j mark k : _}
      (live : r.tasks.read e.task = some (.live tag a))
      (issued : driver.dispatch a =
        EchoLock.request model p b fuel d.stmt (EchoLockStep.worker cell j mark e.store) k)
      (tail : Script driver model p d b fuel cell (Tasks.Selection.after driver r e.task (answer e x y))
        (x + e.record.received.length) (y + e.record.acknowledged.length) es xs finish) :
      Script driver model p d b fuel cell r x y (e::es) ((e.task,answer e x y)::xs) finish

variable {p : Schema.Program} {d : Turn.Code} {b : Budget} {driver : EchoLock.Machine}
    {model : EchoLock.Model} {fuel cell x y : Nat} {es : List Event}
    {xs : List (Tasks.Selection.Input EchoLock.V)} {start finish : EchoLock.Pool}

theorem Script.execute (script : Script driver model p d b fuel cell start x y es xs finish)
    (site : Turn.Site p d) (positive : 0 < cell)
    (depth : 2 ≤ b.depth) (steps : 26 ≤ b.steps) (time : 26 ≤ fuel)
    (found : start.cells.read cell = some ⟨.mutex,2,tally x y⟩) (le : y ≤ x)
    (funds : Funded (x-y) (es.map Event.record)) (valid : ∀ e ∈ es, Valid e) :
    Mixed driver model p b fuel d.stmt cell start (es.map Event.record) finish ∧
      Allowed driver start xs ∧ replay driver start xs = some finish := by
  induction script with
  | done => exact ⟨.done,trivial,rfl⟩
  | other live apart ready _ ih =>
    obtain ⟨offer,step,ran⟩ := Tasks.Selection.advance live ready
    obtain ⟨mixed,allowed,done⟩ := ih ((Other.unchanged apart ran).trans found) le funds valid
    exact ⟨.other live apart ran mixed,prepend offer step allowed done⟩
  | @update r e x y es xs finish tag a j mark k live issued _ ih =>
    obtain ⟨_,_,_,_,shape⟩ := EchoLock.Record.structural site.exit.recorder
    have facts : Posting.Counts e.store e.record := valid e (.head _)
    have captured := (facts.capture site.exit.lock positive j mark).1
    have allowed := List.forall_mem_cons.mp valid
    simp only [List.map_cons,Funded] at funds
    obtain ⟨⟨_,recv,sent,_⟩,bound,tail⟩ := funds
    have ok := (EchoLock.Record.changes (q := report cell e.record) shape rfl rfl
      (clipped x) (clipped y) (small recv) (small sent) depth steps time).1
    rw [credit bound le] at ok
    let value := tally (x + e.record.received.length) (y + e.record.acknowledged.length)
    have ready : Tasks.Selection.Ready r e.task (answer e x y) (driver.dispatch a) := by
      rw [issued,EchoLock.dispatched captured]
      exact ⟨⟨tally x y,fun _ => false,value,Full.unit,found,rfl,ok⟩,trivial⟩
    obtain ⟨offer,step,ran⟩ := Tasks.Selection.advance live ready
    have stored : (Tasks.Selection.after driver r e.task (answer e x y)).cells.read cell =
        some ⟨.mutex,2,value⟩ := by
      have eq := ran
      rw [issued,EchoLock.fire captured found] at eq
      unfold tally at eq
      rw [ok] at eq
      rw [Tasks.State.running.inj eq]
      exact EchoLock.contents (q := report cell e.record)
    have size : x + e.record.received.length - (y + e.record.acknowledged.length) =
        x - y + e.record.received.length - e.record.acknowledged.length := by omega
    obtain ⟨mixed,permit,done⟩ := ih stored (by omega) (size.symm ▸ tail) allowed.2
    exact ⟨.publish live issued captured ran mixed,prepend offer step permit done⟩

theorem Script.realize (script : Script driver model p d b fuel cell start 0 0 es xs finish)
    (site : Turn.Site p d) (positive : 0 < cell)
    (depth : 2 ≤ b.depth) (steps : 26 ≤ b.steps) (time : 26 ≤ fuel)
    (found : start.cells.read cell = some ⟨.mutex,2,EchoLock.stats 0 0⟩)
    (valid : Ordered p es) :
    Allowed driver start xs ∧ replay driver start xs = some finish ∧
      Tasks.Reachable driver (.running start) (.running finish) ∧
      finish.cells.read cell = some ⟨.mutex,2,finalValue (es.map Event.record)⟩ := by
  obtain ⟨mixed,ok,done⟩ := script.execute site positive depth steps time found (by decide)
    valid.order.funded valid.counts
  exact ⟨ok,done,mixed.exactValue found site.exact valid.order depth steps time⟩

#print axioms Script.execute
#print axioms Script.realize
end Makoto.S1.HostLive.StaticFlow.Worker.Capture
