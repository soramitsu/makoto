import HostCellPositiveAction
import HostCellDecisionBytes

/-! Start from the inspected release and both reachable worker orders.
    At that local boundary, parametrize the unconsumed tape by admitted
    host answers. This does not change the reviewed setup's own tape or
    assert that its first reply is positive. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Positive
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open WorkerTurn
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

def Continues (p : Schema.Program) (o : Heap.Oracle) (parse : Parser)
    (z child w : Start) (a : Table) :=
  ∀ tape : HostLive.Machine.Tape emptyObs, let worker := withTape w tape
    let r := a.resume 2 14 worker
    0 < (first worker).status →
    ∃ f b frame inner code t q,
      Child.Dispatch p f b (withTape z tape) root.budget cells 1 0 (withTape child tape) worker ∧
      Read worker t ∧ Entry p worker b frame inner code t q ∧
      let u := r.resume 2 14 (WorkerTurn.opened worker b t)
      Decision.Response p b worker r u ∧
      (∀ out, Choices.Chosen (host p o parse) r 2 out ↔ out = .running u) ∧
      (∀ d, Tasks.Selection.select (host p o parse) r 2 d = some u) ∧
      (∀ out, Choices.Chosen (host p o parse) u 2 out ↔
        Tasks.Fire (host p o parse) u 2 14 (parse q) out) ∧
      ∀ d, Tasks.Selection.select (host p o parse) u 2 d =
        Tasks.Selection.next (host p o parse) u 2 14 d (parse q)

variable {p : Schema.Program} {g : Func} {b : EchoStart.Body}
    {z child w launch : Start} {s : Chain} {o : Heap.Oracle}
    {accept deny : Post.Config} {bytes : List UInt8}

theorem localRun (ok : EchoHandoff.verify p = true)
    (d : Child.Dispatch p g b z root.budget cells 1 0 child w)
    {sp : Span} (worker : EchoStart.Worker p g b sp)
    (a : Table) (o : Heap.Oracle) (parse : Parser) : Continues p o parse z child w a := by
  obtain ⟨_,_,_,b',_,_,_,point⟩ := EchoHandoff.verified ok
  cases Option.some.inj (worker.receive.worker.symm.trans point.worker.receive.worker)
  have sameCode := Option.some.inj (worker.body.symm.trans point.worker.body)
  have sameBody := readback b
  rw [sameCode,readback] at sameBody
  cases sameBody
  intro tape v r positive
  have updated := replay d tape
  have slot : r.tasks.read 2 = some (.live 14 v) := rfl
  obtain ⟨code,t,q,read,entry,actual⟩ := workerAction point updated ok positive slot o parse
  exact ⟨_,_,_,_,code,t,q,updated,read,entry,actual⟩

def Orders (p : Schema.Program) (s : Chain) (o : Heap.Oracle) (parse : Parser) :=
  ∃ launch z child w accept, let r := resultPool (incoming s o launch) z child true
    let left := r.resume 2 14 w
    let right := (r.resume 1 10 (Choices.held z true accept)).resume 2 14 w
    left.tasks.read 1 = some (.live 10 (back z (some 2))) ∧
    right.tasks.read 1 = some (.live 10 (Choices.held z true accept)) ∧
    ∀ a, a = left ∨ a = right →
      Tasks.Reachable (host p o parse) (.running s.firstPool) (.running a) ∧
      a.tasks.read 2 = some (.live 14 w) ∧ Continues p o parse z child w a

private theorem append {m : Mutex.Machine} {a u t : Choices.State}
    (prior : Tasks.Reachable m a u) (steps : Tasks.Reachable m u t) : Tasks.Reachable m a t := by
  induction steps with
  | refl => exact prior
  | step _ move ih => exact .step ih move

theorem ordersChecked [Meaning] (checked : Decision.Checked p s launch z child g deny accept)
    (one : o 0 = true) (two : o 1 = true) (parse : Parser) : Orders p s o parse := by
  obtain ⟨_,input⟩ := checked.inspect
  obtain ⟨_,_,fn⟩ := checked.launchFn
  obtain ⟨_,refused⟩ := checked.refused
  obtain ⟨_,granted⟩ := checked.granted
  obtain ⟨before,_,_,_,w,worker,d,rows⟩ :=
    Choices.exhaustive input fn one two refused granted (handle p parse)
  refine ⟨launch,z,child,w,accept,?_⟩
  intro r left right
  refine ⟨rfl,rfl,fun a either => ⟨?_,?_,localRun checked.handoff d worker a o parse⟩⟩
  · rcases either with rfl|rfl
    · exact append before (Choices.reachable rows .childFirst).1
    · exact append before (Choices.reachable rows .together).1
  · rcases either with rfl|rfl <;> rfl

theorem ordersFromBytes (ok : Decision.inspect bytes = some (p,s)) (parse : Parser) :
    (∀ q, Raw.Represents bytes q ↔ q = p) ∧ Orders p s grant parse := by
  letI : Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  obtain ⟨unique,_,_,_,_,_,_,checked,_⟩ := Decision.inspectSound ok
  exact ⟨unique,ordersChecked checked rfl rfl parse⟩

#print axioms localRun
#print axioms ordersChecked
#print axioms ordersFromBytes
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Positive
