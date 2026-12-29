import HostCellPositiveFrame

/-! Continue a positive first receive to the real parser entry.
    The parser continuation receives the full checked state. No
    parser result or scheduler effect is supplied by this proof. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Positive
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open WorkerTurn
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

abbrev Parser := Suspended → Act

def handle (p : Schema.Program) (parse : Parser) (q : Start) : Act :=
  if q.ctrl.ticks == 22 then
    if prepared q then ((advanceFrame p q).map parse).getD (.fault .invalid) else .fault .invalid
  else WorkerTurn.handle p q

abbrev host (p : Schema.Program) (o : Heap.Oracle) (parse : Parser) :=
  Choices.machine p o (handle p parse)

variable {p : Schema.Program} {f frame sender : Func}
  {b : EchoStart.Body} {next : Span} {sp : EchoFrameCall.Spans}
  {inner : EchoHandoff.Inner} {code : Raw.Block} {z child w q : Start}
  {t : Store} {o : Heap.Oracle} {parse : Parser} {a : Table}

/-- A reply at the first receive is supplied by the active host tape.
    Replacing the tape consistently in the three dispatch records leaves
    control, the loan layout, heap state and caller data unchanged. -/
def withTape (q : Start) (tape : HostLive.Machine.Tape emptyObs) : Start :=
  {q with data := {q.data with host := {q.data.host with tape}}}

theorem replay (d : Child.Dispatch p f b z root.budget cells 1 0 child w)
    (tape : HostLive.Machine.Tape emptyObs) :
    Child.Dispatch p f b (withTape z tape) root.budget cells 1 0
      (withTape child tape) (withTape w tape) :=
  ⟨d.controls,d.boot,d.ran,d.loaded,d.caller,d.service,d.suspended,d.space,
   ⟨d.stable.1,d.stable.2.1,rfl,d.stable.2.2.2⟩,d.held,d.free,d.typed,d.ext,d.present,d.ranges⟩

theorem forwarded (held : q.aux = Child.rights cells.mu cells.atom)
    (name : q.ctrl.live.fid = 7) (cost : q.ctrl.ticks = 22) :
    (host p o parse).dispatch q = handle p parse q := by
  have no : launchCheck q = false := by simp [launchCheck,atLoop,name]
  have miss : advance p root.budget q (.take 12 8 24 7) = none := by simp [advance,name,guard]
  have notMade : Mutex.make p root.budget q = none := by simp [Mutex.make,miss]
  have outside : locateAt p o q = none := by simp [locateAt,no,guard]
  have old : (Choices.legacy p o).dispatch q = .fault .invalid := by
    simp [Choices.legacy,combined,held,Child.rights,Mutex.dispatch,notMade,Mutex.wrap,
      rest,cost,name,dispatch,outside]
  have free : spent Raw.machine root.budget q.ctrl = false := by
    unfold spent
    split <;> simp [cost,root]
  simp [host,Choices.machine,old,Choices.route,free,name]

theorem issued (point : EchoHandoff.Bridge p f frame sender b next sp inner)
    (d : Child.Dispatch p f b z root.budget cells 1 0 child w)
    (ok : EchoHandoff.verify p = true) (body : frame.body = some code) (read : Read w t) :
    (host p o parse).dispatch (WorkerTurn.opened w b t) = parse (parser w b inner frame code t) := by
  have tick : (WorkerTurn.opened w b t).ctrl.ticks = 22 := rfl
  rw [forwarded (q := WorkerTurn.opened w b t) d.held.2 rfl tick]
  simp [handle,tick,guardOk d,enters point d ok body read]

theorem workerAction (point : EchoHandoff.Bridge p f frame sender b next sp inner)
    (d : Child.Dispatch p f b z root.budget cells 1 0 child w)
    (ok : EchoHandoff.verify p = true) (positive : 0 < (first w).status)
    (active : a.tasks.read 2 = some (.live 14 w)) (o : Heap.Oracle) (parse : Parser) :
    ∃ code t q, Read w t ∧ Entry p w b frame inner code t q ∧
      let u := a.resume 2 14 (WorkerTurn.opened w b t)
      Decision.Response p b w a u ∧
      (∀ out, Choices.Chosen (host p o parse) a 2 out ↔ out = .running u) ∧
      (∀ d, Tasks.Selection.select (host p o parse) a 2 d = some u) ∧
      (∀ out, Choices.Chosen (host p o parse) u 2 out ↔
        Tasks.Fire (host p o parse) u 2 14 (parse q) out) ∧
      ∀ d, Tasks.Selection.select (host p o parse) u 2 d =
        Tasks.Selection.next (host p o parse) u 2 14 d (parse q) := by
  obtain ⟨_,code,body⟩ := target point
  obtain ⟨t,read,res⟩ := WorkerTurn.positive d point ok positive
  have start : (host p o parse).dispatch w = .next (WorkerTurn.opened w b t) := by
    obtain ⟨_,_,_,_,_,_,_,eq,_⟩ := d.controls
    have tick : w.ctrl.ticks = 1 := by rw [eq]; rfl
    rw [host,Choices.forward d]
    simp [handle,WorkerTurn.handle,tick,WorkerTurn.continued read]
  refine ⟨code,t,_,res,layout point d body res,?_⟩
  intro u
  have nextSlot : u.tasks.read 2 = some (.live 14 (WorkerTurn.opened w b t)) := rfl
  have step := issued (o := o) (parse := parse) point d ok body res
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp only [Decision.Response,if_pos positive]
    exact ⟨t,res,read,rfl⟩
  · intro out
    constructor
    · rintro ⟨_,_,found,fire⟩
      rw [active] at found
      cases found
      rw [start] at fire
      cases fire; rfl
    · rintro rfl
      exact ⟨_,_,active,by rw [start]; exact .next⟩
  · intro choice
    simp [Tasks.Selection.select,active,start,Tasks.Selection.next,u]
  · intro out
    constructor
    · rintro ⟨_,_,found,fire⟩
      rw [nextSlot] at found
      cases found
      rw [step] at fire
      exact fire
    · intro fire
      exact ⟨_,_,nextSlot,by rw [step]; exact fire⟩
  · intro choice
    simp [Tasks.Selection.select,nextSlot,step]

#print axioms replay
#print axioms forwarded
#print axioms issued
#print axioms workerAction
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Positive
