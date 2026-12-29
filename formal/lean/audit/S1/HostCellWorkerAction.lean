import HostCellWorkerClose
import HostCellChoicesProgram

/-! A concrete scheduler action for the service entry. One action runs
    ordinary code up to a positive read or to the first shared operation.
    The old word is supplied only by the scheduler's firing rule. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.WorkerTurn
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def save (q : Start) (c : Config) (m : Mem) : EchoCounter.K Start := fun i v =>
  install q c {m with calls := HostLive.Machine.put m.calls (EchoCounter.put m.calls.live.store i v)}

/-- The scheduler checks the cells and updates slot 35 when firing this
    action. Reject a different suffix instead of interpreting it as Echo. -/
def finish (p : Schema.Program) (q : Start) : Option Act := do
  guard (EchoClose.accepts p)
  let m ← perform p endOps q.data.host
  let c ← EchoStart.run p root.budget [{},{},{}] q.ctrl
  return .atomic 2 3 (EchoCounter.op .service (save q c m))

def service (p : Schema.Program) (w : Start) : Act :=
  match receive p w with
  | some (false,q) => .next q
  | some (true,q) => (finish p q).getD (.fault .invalid)
  | none => .fault .invalid

variable {p : Schema.Program} {g frame sender : Func} {z child w : Start}
  {b : EchoStart.Body} {sp : Span} {frameSp : EchoFrameCall.Spans} {inner : EchoHandoff.Inner}
  {loc : Nat → Span} {sites : EchoCounter.Site → Stmt} {o : Heap.Oracle} {r u : Table}

def continuation (w : Start) (b : EchoStart.Body) (t : Store) :=
  save (stopped w b t) (control w b) (closed w t)

theorem issued (d : Child.Dispatch p g b z root.budget cells 1 0 child w)
    (point : EchoHandoff.Bridge p g frame sender b sp frameSp inner)
    (ok : EchoHandoff.verify p = true) (close : EchoClose.Bundle p g loc b.code sites)
    (accepted : EchoClose.accepts p = true) (no : (first w).status ≤ 0) :
    ∃ t, EchoReceive.Result 1 (EchoStart.bytes 4096) 0 (first w) t ∧ EchoClose.Live t 1 0 ∧
      receive p w = some (true,stopped w b t) ∧
      service p w = .atomic 2 3 (EchoCounter.op .service (continuation w b t)) := by
  obtain ⟨t,read,res,h⟩ := nonpositive d point ok no
  refine ⟨t,res,h,read,?_⟩
  have run := runClose d point.worker close h
  have atEnd := cursor close w
  have same : finish p (stopped w b t) =
      some (.atomic 2 3 (EchoCounter.op .service (continuation w b t))) := by
    simp only [finish,accepted,guard,if_true,pure,Option.bind_eq_bind,Option.bind_some,stopped,
      install,run,atEnd]
    rfl
  rw [service,read]
  simp only [same,Option.getD_some]

theorem action {x : Int}
    (d : Child.Dispatch p g b z root.budget cells 1 0 child w)
    (point : EchoHandoff.Bridge p g frame sender b sp frameSp inner)
    (ok : EchoHandoff.verify p = true) (close : EchoClose.Bundle p g loc b.code sites)
    (accepted : EchoClose.accepts p = true)
    (found : r.cells.read 2 = some ⟨.atomic,3,EchoCounter.word x⟩) :
    Tasks.Fire (Choices.machine p o (service p)) r 2 14 (service p w) (.running u) ↔
      if 0 < (first w).status then
        ∃ t, EchoHandoff.Opened initial t 1 (EchoStart.bytes 4096) 0 1 (first w) ∧
          receive p w = some (false,opened w b t) ∧ u = r.resume 2 14 (opened w b t)
      else
        ∃ t, EchoReceive.Result 1 (EchoStart.bytes 4096) 0 (first w) t ∧ EchoClose.Live t 1 0 ∧
          receive p w = some (true,stopped w b t) ∧
          u = (r.resume 2 14 (continuation w b t 35 (EchoCounter.word x))).replaceCell 2
            (some ⟨.atomic,3,EchoCounter.word ((x+1) % (2:Int)^64)⟩) := by
  split
  · rename_i yes
    obtain ⟨t,read,res⟩ := positive d point ok yes
    have eq : service p w = .next (opened w b t) := by simp [service,read]
    rw [eq]
    constructor
    · intro step
      cases step
      exact ⟨t,res,read,rfl⟩
    · rintro ⟨v,_,other,rfl⟩
      rw [read] at other
      have same := congrArg Prod.snd (Option.some.inj other)
      dsimp only at same
      rw [same]
      exact .next
  · rename_i no
    obtain ⟨t,res,h,read,eq⟩ := issued d point ok close accepted (by omega)
    rw [eq,Choices.increment found,Tasks.State.running.injEq]
    constructor
    · exact fun step => ⟨t,res,h,read,step⟩
    · rintro ⟨v,_,_,other,rfl⟩
      rw [read] at other
      have same := congrArg Prod.snd (Option.some.inj other)
      dsimp only [stopped,install,afterRead,HostLive.Machine.put] at same
      have eq := congrArg (fun q : Start => q.data.host.calls.live.store) same
      change t = v at eq
      rw [eq]

#print axioms issued
#print axioms action
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.WorkerTurn
