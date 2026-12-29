import HostCellFiniteMeeting

/-! A completion makes task 2 done in the very step that posts its
    notification. The terminal worker and the resumed caller have no further step. -/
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

theorem post (job : Park.Worker p f s g w r)
    (sent : Wake.deliver p w outs m = some m') :
    worker p f outs ⟨present r u,m,phase⟩ = some ⟨present (Park.finished r) u,m',phase⟩ ∧
    Tasks.Step (full p f) (.running (present r u)) (.running (present (Park.finished r) u)) := by
  have live : (present r u).tasks.read 2 = some (.live 14 w) := job.child
  have choose : Tasks.Selection.select (full p f) (present r u) 2 {} =
      some (Park.finished (present r u)) := by
    rw [Tasks.Selection.select,live]
    simp only [job.returned]
    rfl
  have done : (Park.finished (present r u)).tasks.read 2 = some (.done 14 Raw.Full.unit) := rfl
  rw [← exchange]
  constructor
  · simp only [worker,live,choose,done,sent,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  · apply Tasks.Step.schedule live
    rw [job.returned]
    exact .finish (by decide)

theorem noReplay : worker p f outs ⟨present (Park.finished r) u,m,phase⟩ = none := by
  have stopped : (present (Park.finished r) u).tasks.read 2 =
      some (.done 14 Raw.Full.unit) := rfl
  simp only [worker,stopped]

theorem pause (site : Park.park p b u = some (saved p b u))
    (wake : Park.Delivery p b u w now cancel timeout) :
    caller p b now (codes cancel timeout) (start r u) = some (asleep p b r u) := by
  have live : (present r u).tasks.read 1 = some (.live 10 u) := rfl
  simp only [caller,start,live,site,wake.blocked,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  rfl

theorem redeem (site : Park.park p b u = some (saved p b u))
    (wake : Park.Delivery p b u w now cancel timeout) :
    caller p b now (codes cancel timeout) (credit r u) = some (result p b r u) := by
  have live : (present (Park.finished r) u).tasks.read 1 = some (.live 10 u) := rfl
  have delivered : Park.respond (.saved u (saved p b u)) (number 0 .I64) =
      .returned (Park.resume p b u) := by
    have h := congrArg Cooperative.Thread.continuation wake.consumed
    exact h
  simp only [caller,credit,live,site,wake.immediate,Option.bind_eq_bind,Option.bind_some,delivered,
    reply,overwrite,result]

theorem waitOnly :
    caller p b now outs (asleep p b r u) = none := by
  have live : (present r u).tasks.read 1 = some (.live 10 u) := rfl
  simp only [caller,asleep,live]
  rfl

theorem consume (wake : Park.Delivery p b u w now cancel timeout) :
    caller p b now (codes cancel timeout) (pending p b r u) = some (result p b r u) := by
  have live : (present (Park.finished r) u).tasks.read 1 = some (.live 10 u) := rfl
  simp only [caller,pending,live,Option.isSome_some,guard,if_true,pure,Option.bind_eq_bind,
    Option.bind_some,saved,wake.consumed,reply,overwrite,result]

theorem stopped : caller p b now outs (result p b r u) = none := by
  have live : (present (Park.finished r) (Park.resume p b u)).tasks.read 1 =
      some (.live 10 (Park.resume p b u)) := rfl
  simp only [caller,result,live]

#print axioms post
#print axioms noReplay
#print axioms pause
#print axioms redeem
#print axioms waitOnly
#print axioms consume
#print axioms stopped

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Meeting
