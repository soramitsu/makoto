import HostCellFiniteMeetingBound
import HostCellFiniteDropRetry

/-! Continue from the actual resumed caller. Decode its next load and
    fire it against the worker's cell. Run the comparison from the value
    installed by that action and pass the resulting pool to cleanup. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Meeting
open Schema Raw.Full SharedCells HostReserve.VC.Package.Echo.Parent
open Retire (Cleared Resident Released Erased aligned afterCounter afterMutex residual)
open Owners (baseTable)
open Mutex.Lifetime.Retire (Cells erase)
open Ending (Ctrl)
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

variable {bs : List UInt8} {p : Schema.Program} {f : Func} {s : Chain} {z child g : Start}
    {a u v q w : Start} {r t : Table} {name : Nat → Nat} {b : Raw.Budget} {last : Ctrl}

open Raw.Full.Goal hiding present
open Joint (present)
open Park (codes)
open Park.Recheck (limit)

variable {now : Nat} {cancel timeout : Int} {m m' : Cooperative.Meta Raw.Full.Value}
    {phase : Phase} {outs : Cooperative.Codes Raw.Full.Value}

open Worker.Joint.Single (cells)
open Park.Recheck (sites save loaded polledAgain)

def request (p : Schema.Program) (v : Start) : Option Act := do
  let .block w :: _ := v.ctrl.live.stack | none
  let some (.shared (.atomic 2)) := v.aux 17 | none
  let (stmt,_) ← Raw.machine.fetch w
  EchoCounter.request (EchoCounter.refs .poll cells.mu cells.atom) 3 stmt (save p v)

def poll (p : Schema.Program) (f : Func) (s : Snapshot) : Option Table := do
  let .resumed := s.phase | none
  let some (.live 10 resumed) := s.pool.tasks.read 1 | none
  let v ← runPathAt limit p f sites resumed
  let act ← request p v
  let next ← Tasks.Selection.next (full p f) (present s.pool v) 1 10 {} act
  let some (.live 10 after) := next.tasks.read 1 | none
  let q ← runPathAt limit p f Detach.compareSites after
  return present next q

theorem issued (path : Park.Recheck.Repeated p f u v q) :
    request p v = some (.atomic 2 3 (EchoCounter.op .poll (save p v))) := by
  obtain ⟨_,_,_,_,stack,fetch,slot,_,act⟩ := path.load
  simp only [request,stack,slot,fetch,Option.bind_eq_bind,Option.bind_some,act]

theorem reread (job : Park.Worker p f s g w r) :
    let atSite := present (result p limit r u).pool v
    let act := EchoCounter.op .poll (save p v)
    let next := polledAgain p r v
    Tasks.Selection.next (full p f) atSite 1 10 {} (.atomic 2 3 act) = some next ∧
      Tasks.Fire (full p f) atSite 1 10 (.atomic 2 3 act) (.running next) := by
  intro atSite act next
  have found : atSite.cells.read 2 = some ⟨.atomic,3,EchoCounter.word 1⟩ := job.incremented
  have equal : EchoCounter.after atSite 1 10 2 3 .poll (save p v) 1 = next := by
    simp only [EchoCounter.after,atSite,result,next,polledAgain,Tasks.Pool.resume,
      Tasks.Pool.replaceCell,present,Tasks.Table.put,Tasks.Pool.mk.injEq,Tasks.Table.mk.injEq,
      true_and,and_true]
    funext i
    by_cases eq : i = 1 <;> simp [eq]
  rw [← equal]
  constructor
  · rw [Tasks.Selection.next,Tasks.Selection.readCell_iff.mpr found]
    rfl
  · exact (EchoCounter.transition rfl found).mpr rfl

theorem paths (ok : Park.Recheck.check bs = some (p,f,s,z,child,g,u,v,q,last)) :
    runPathAt limit p f sites (Park.resume p limit u) = some v ∧
    runPathAt limit p f Detach.compareSites (loaded p v) = some q := by
  simp only [Park.Recheck.check,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,Prod.exists] at ok
  obtain ⟨p,f,s,z,child,g,_,_,_,_,u,_,_,_,v,q,path,_,_,_,_,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := ok
  simp only [Park.Recheck.retry,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at path
  obtain ⟨_,a,_,_,_,_,_,b,_,_,rfl,rfl⟩ := path
  exact ⟨a,b⟩

theorem selected (ok : Park.Recheck.check bs = some (p,f,s,z,child,g,u,v,q,last))
    (job : Park.Worker p f s g w r) :
    poll p f (result p limit r u) = some (present (polledAgain p r v) q) := by
  have live : (result p limit r u).pool.tasks.read 1 =
      some (.live 10 (Park.resume p limit u)) := rfl
  have phase : (result p limit r u).phase = .resumed := rfl
  have again : (polledAgain p r v).tasks.read 1 = some (.live 10 (loaded p v)) := rfl
  have next := (reread (v := v) (u := u) job).1
  obtain ⟨a,b⟩ := paths ok
  simp only [poll,phase,live,a,issued (Park.Recheck.fromBytes ok).2.compared,next,again,b,
    Option.bind_eq_bind,Option.bind_some,Option.pure_def]

#print axioms issued
#print axioms reread
#print axioms paths
#print axioms selected

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Meeting
