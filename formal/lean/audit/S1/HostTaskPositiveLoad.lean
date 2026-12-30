import HostTaskPositiveClosed
import HostCellWorkerAction

/-! Read the shared completion counter. The scheduled cell supplies
    the word when the action fires. Repeated polls may overwrite a prior
    load or comparison if the two slots own no resources. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Positive
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open Mutex (Start generic)
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b : Raw.Budget} {q v w u : Start}
    {xs : List Nat} {n : Nat} {x : Int}
variable {t r g : Start} {a : Limit}

open Worker.Joint.Single (cells)
variable {act : Mutex.Act}

def canWrite (g : Start) (i : Nat) :=
  (g.aux i).isNone && (store g).locals[i]?.any (fun v => v.owners.isEmpty)

def pollSite (g : Start) : Bool :=
  match g.ctrl.live.stack,g.aux 17 with
  | .block w :: _,some (.shared (.atomic 2)) =>
    (Raw.machine.fetch w).any fun pair => decide (EchoCounter.recognize pair.1 = some .poll)
  | _,_ => false

def save (p : Schema.Program) (b : Raw.Budget) (g : Start) : EchoCounter.K Start :=
  WorkerTurn.save g (Raw.step Raw.machine p b {} g.ctrl).state g.data.host

def resume (p : Schema.Program) (b : Raw.Budget) (g : Start) (x : Int) :=
  save p b g 46 (EchoCounter.word x)

def load (p : Schema.Program) (b : Raw.Budget) (g : Start) : Option Mutex.Act := do
  guard (active g && (reached g).isSome && EchoCounter.accepts p &&
    place Raw.machine g.ctrl.live.stack == 68 && pollSite g &&
    canWrite g 46 && canWrite g 47)
  let e := Raw.step Raw.machine p b {} g.ctrl
  guard (!spent Raw.machine b g.ctrl && e.status == .running && e.state.ticks == g.ctrl.ticks+1)
  return .atomic 2 3 (EchoCounter.op .poll (save p b g))

structure Request (p : Schema.Program) (b : Raw.Budget) (g : Start) (act : Mutex.Act) : Prop where
  on : active g = true
  met : ∃ a, Met g a
  code : EchoCounter.accepts p = true
  site : place Raw.machine g.ctrl.live.stack = 68
  read : ∃ w tail stmt next, g.ctrl.live.stack = .block w :: tail ∧
    Raw.machine.fetch w = some (stmt,next) ∧ g.aux 17 = some (.shared (.atomic 2)) ∧
    EchoCounter.recognize stmt = some .poll ∧
    EchoCounter.request (EchoCounter.refs .poll cells.mu cells.atom) 3 stmt (save p b g) =
      some act
  writable : canWrite g 46 = true ∧ canWrite g 47 = true
  room : spent Raw.machine b g.ctrl = false
  running : (Raw.step Raw.machine p b {} g.ctrl).status = .running
  time : (Raw.step Raw.machine p b {} g.ctrl).state.ticks = g.ctrl.ticks+1
  result : act = .atomic 2 3 (EchoCounter.op .poll (save p b g))

theorem loaded (ok : load p b g = some act) : Request p b g act := by
  simp only [load,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Bool.and_eq_true,beq_iff_eq,
    Option.isSome_iff_exists,Bool.not_eq_true'] at ok
  obtain ⟨_,⟨⟨⟨⟨⟨⟨on,⟨a,bound⟩⟩,valid⟩,site⟩,tag⟩,dest⟩,cmp⟩,
    _,⟨⟨room,run⟩,time⟩,rfl⟩ := ok
  refine ⟨on,⟨a,met bound⟩,valid,site,?_,⟨dest,cmp⟩,room,run,time,rfl⟩
  unfold pollSite at tag
  split at tag <;> try contradiction
  rename_i w tail stack held
  simp only [Option.any_eq_true,Prod.exists,decide_eq_true_eq] at tag
  obtain ⟨stmt,next,found,recognized⟩ := tag
  refine ⟨w,tail,stmt,next,stack,found,held,recognized,?_⟩
  have res : EchoCounter.resolve (EchoCounter.refs .poll cells.mu cells.atom) 3 stmt =
      some (.poll,2) := EchoCounter.identified recognized cells.mu 3 (by decide : 0 < 2)
  rw [EchoCounter.request,res]
  rfl

theorem writable (ok : canWrite g n = true) :
    EchoCounter.writable (store g) n ∧ g.aux n = none := by
  simp only [canWrite,Bool.and_eq_true,Option.isNone_iff_eq_none,Option.any_eq_true,
    List.isEmpty_iff] at ok
  exact ⟨ok.2,ok.1⟩

#print axioms loaded
#print axioms writable

end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Positive
