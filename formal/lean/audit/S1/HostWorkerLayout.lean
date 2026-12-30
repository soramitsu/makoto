import HostWorkerCount

/-! Check the worker declaration once. It has neither the allocation
    effect needed by the wrapper nor a raw local in which to issue a
    new cell. Shared parameters are allowed. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open WorkerTurn (Config Mem)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {q v : Start} {m : Mutex.Machine}
    {r t u : Table} {i tag j n : Nat}

open Constructor

def plain : Schema.Ty → Bool
  | .Mutex _ | .Atomic _ => false
  | _ => true

def layout (p : Schema.Program) : Bool :=
  (p.fns[7]?.any fun f => !f.effects.contains .Alloc && f.locals.all fun l => plain l.ty)
    && p.fns[21]?.any fun f => f.body.isNone

theorem workerFrame {f : Func} (code : layout p = true) (found : p.fns[7]? = some f) :
    .Alloc ∉ f.effects ∧ ∀ l ∈ f.locals, plain l.ty = true := by
  simp [layout,found] at code
  exact code.1

theorem atomicDecl (code : layout p = true) :
    ∃ f, p.fns[21]? = some f ∧ f.body = none := by
  cases found : p.fns[21]? with
  | none => simp [layout,found] at code
  | some f =>
    simp [layout,found] at code
    exact ⟨f,rfl,code.2⟩

theorem callerSlot {s : Constructor.Site} {f g : Func} (active : q.ctrl.live.fid = 7)
    (h : Called p b q s f g) : p.fns[7]? = some f := by
  obtain ⟨_,_,_,_,top,found⟩ := h.reads
  have aligned := h.active
  simp [Constructor.next,Static.fetched' top found h.room (adv := {}) rfl,
    Raw.plan,Raw.invoke,h.target,h.bodyless,Raw.act,active] at aligned
  rw [aligned]
  exact h.here

theorem noNew (code : layout p = true) (active : q.ctrl.live.fid = 7) (b : Raw.Budget) :
    Constructor.make p b q = none ∧ wrapper p b q = none := by
  constructor
  · cases ans : Constructor.make p b q with
    | none => rfl
    | some d =>
      obtain ⟨f,_,called,payload⟩ := (Constructor.prepared ans).source
      obtain ⟨dest,found,_,kind⟩ := payload.layout
      have clean := (workerFrame code (callerSlot active called)).2 dest (List.mem_of_getElem? found)
      cases h : d.cell.kind <;> rw [h] at kind <;> rw [kind.1] at clean <;> contradiction
  cases ans : wrapper p b q with
  | none => rfl
  | some w =>
    obtain ⟨_,_,_,_,called,_,effect,_⟩ := (verified ans).call
    exact False.elim ((workerFrame code (callerSlot active called)).1 effect)

#print axioms workerFrame
#print axioms atomicDecl
#print axioms callerSlot
#print axioms noNew

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration
