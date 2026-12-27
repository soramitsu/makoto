import EchoWorkerPlan

/-! Read the scheduler event from the original worker store. The
    equality test checks the cell, both words and the selected task.
    This observation does not decide the operational firing relation. -/
namespace Makoto.S1.HostLive.StaticFlow.Worker.Capture
open Schema Raw Full Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {d : Turn.Code} {s t : Store} {m : Calls.State}
    {fd parent : Int} {b : Budget} {base : Meaning} {fuel n u : Nat} {obs : Machine.Obs}
    {w z : IOState obs} {xs : List Int} {rs : List Record}

variable {cell j mark task : Nat} {stmt : Stmt} {e : Event} {es : List Event}

def agrees (p : Schema.Program) (stmt : Stmt) (cell j mark task : Nat) (e : Event) : Bool :=
  task == e.task && (EchoLock.capture p stmt (EchoLockStep.worker cell j mark e.store)).any fun q =>
    q.id == cell && decide (q.got = (report cell e.record).got) &&
      decide (q.put = (report cell e.record).put)

theorem agreesIff : agrees p stmt cell j mark task e = true ↔ task = e.task ∧
    EchoLock.capture p stmt (EchoLockStep.worker cell j mark e.store) = some (report cell e.record) := by
  simp only [agrees,Bool.and_eq_true,beq_iff_eq,Option.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨same,⟨i,got,put⟩,captured,⟨index,a⟩,b⟩
    simp only [report] at index a b
    subst i got put
    exact ⟨same,captured⟩
  · rintro ⟨same,h⟩
    exact ⟨same,_,h,⟨rfl,rfl⟩,rfl⟩

theorem Ordered.observed (order : Ordered p es) (site : Turn.Site p d)
    (positive : 0 < cell) (j mark : Nat) :
    es.all (fun a => agrees p d.stmt cell j mark a.task a) = true := by
  refine List.all_eq_true.mpr ?_
  intro a mem
  have counts : Posting.Counts a.store a.record := order.counts a mem
  exact agreesIff.mpr ⟨rfl,(counts.capture site.exit.lock positive j mark).1⟩

theorem fromFork {c : EchoParent.Cells} {up : Store}
    (fork : EchoParent.Fork p c fd parent up) (site : Turn.Site p d)
    (active : m.live.fid = 7) (views : m.live.views = []) (room : 0 < m.room)
    (worker : Budget) (setup : 11 ≤ worker.steps) (depth : 1 < worker.depth)
    (sendDepth : 0 < b.depth) (steps : d.bound ≤ b.steps) (enough : 10 * d.bound + 4 ≤ fuel)
    (base : Meaning) (w : IOState obs) (task : Nat) :
    EchoParent.FirstRead p d.fn d.body d.span c fd parent (c.worker fd parent) m w.world w.tape worker ∧
    ∃ es last z, Stream p d m fd parent base b fuel task 0 (EchoStart.initialized fd parent) w initial 0 es last z ∧
      Turn.Finish p d m fd parent last z ∧ Ordered p es ∧
      es.all (fun e => agrees p d.stmt c.mutexId c.counterId c.counterTag task e) = true := by
  obtain ⟨read,rs,last,z,net,run,close,_,scheduled,_⟩ := fork.handle site active views room worker
    setup depth sendDepth steps enough base w
  obtain ⟨events,stream,eq,each⟩ := extract task run
  refine ⟨read,events,last,z,stream,close,⟨by rw [eq]; exact scheduled,fun e h => (each e h).1⟩,
    List.all_eq_true.mpr ?_⟩
  intro e h
  obtain ⟨facts,id⟩ := each e h
  exact agreesIff.mpr ⟨id.symm,(Posting.Counts.capture facts site.exit.lock c.legal.1 _ _).1⟩

#print axioms agreesIff
#print axioms Ordered.observed
#print axioms fromFork
end Makoto.S1.HostLive.StaticFlow.Worker.Capture
