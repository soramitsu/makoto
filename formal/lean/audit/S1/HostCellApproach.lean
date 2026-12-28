import HostCellOrdinary

/-! The qualified input gives two failed environment reads and listener
    descriptor one. Capacity zero chooses site 27 and its no-wake sentinel,
    skipping task_current. Recover the first accept directly from this
    execution. No post-allocation locals or counters are supplied. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept
open Schema Raw.Full SharedCells HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

def setupSites : List Nat := [25,26,27,0,30,31,32,32,0,32]
def acceptSites : List Nat := [33,34,37,0,38,0,40,41,42,43,0,45,46,47,0,49]

def parentSlots (q : Start) : Option HostSpawn.Snapshot := do
  let some (Raw.Full.Value.node (.number socket .I64) []) := (store q).locals[27]? | none
  let some (Raw.Full.Value.node (.number id .U64) []) := (store q).locals[21]? | none
  return attach q socket id

def poll (q : Start) (n : Nat) : Bool :=
  let s := store q
  decide (47 < s.locals.length) && s.locals.all (fun v => v.owners.isEmpty) && s.tickets.isEmpty &&
    s.locals[3]? == some (number 0 .U64) && s.locals[5]? == some (number 1 .I64) &&
    s.locals[21]? == some (number 0 .U64) && s.locals[22]? == some (number n .U64) &&
    available s 26 && available s 44

def atLoop (q : Start) (pc steps : Nat) : Bool :=
  q.ctrl.live.fid == 10 && q.ctrl.saved.isEmpty && !q.ctrl.live.unlock &&
  !q.ctrl.live.waited && q.ctrl.ticks == steps &&
  q.data.host.calls.live.fid == 10 && q.data.host.calls.saved.isEmpty &&
  q.data.host.calls.live.views.isEmpty && q.data.host.calls.live.back.isEmpty &&
    match q.ctrl.live.stack with
    | [.block w,.loop l .body false,.block outer] =>
        w.pc == pc && l.site == 32 && outer.pc == 22
    | _ => false

def headerCheck (q : Start) :=
  atLoop q 0 45 && poll q 0 && q.data.host.world.history.length == 3 &&
    (store q).locals[18]? == some (bit true) && (store q).locals[19]? == some (number 0 .U64) &&
    (store q).locals[20]? == some empty

def sharedCopy (q : Start) :=
  match q.ctrl.live.stack with
  | .block w :: _ => (Raw.machine.fetch w).any fun (pair : Schema.Stmt × Raw.Window) =>
      EchoShared.instruction pair.1 == some (EchoShared.Op.copy 50 31 32 12)
  | _ => false

def launchCheck (q : Start) :=
  atLoop q 10 57 && poll q 1 && q.data.host.world.history.length == 4 &&
    (store q).locals[26]? == some (number 1 .I64) && (store q).locals[27]? == some (number 1 .I64) &&
    sharedCopy q && [31,32,33,34,35].all (hole q)

def approach (p : Schema.Program) (s : Chain) : Option (Start × Start) := do
  let f ← p.fns[10]?
  let header ← runPath p f setupSites (s.success grant)
  guard (headerCheck header)
  let launch ← runPath p f acceptSites header
  guard (launchCheck launch)
  return (header,launch)

def verify (p : Schema.Program) : Option (Chain × Start × Start) := do
  let s ← Mutex.join p
  return (s,← approach p s)

theorem partition : setupSites.length = 10 ∧ acceptSites.length = 16 ∧
    (setupSites ++ acceptSites).length = 26 := by decide

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept
