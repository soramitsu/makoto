import HostTypedSharedSource

/-! Link the actual worker references to both published cells.
    Retain both lookups and their refinements at later prefixes,
    even if that particular worker has retired in the meantime. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open HostReserve.VC.Package.Echo.Parent (emptyObs grant root)
open Mutex.Accept Mutex.Accept.Continuous
open Mutex (Start)
open Mutex.Accept.WorkerTurn (Config Mem)
namespace SharedFrames

open Makoto.S1.Cooperative.Network
open Passage.Frontier
open HostReserve.VC (actual)
variable {p : Schema.Program} {worker caller : Raw.Budget}
    {level minimum slice : Nat} {m : Mutex.Machine} {o : Heap.Oracle}
    {obs target : Machine.Obs} {x y : Node obs} {pick : Profiles.Policy}
    {a : HostReserve.VC.Input} {bs : List UInt8} {ids : List Nat} {fid : Nat}
    {drivers : Coverage.Drivers}

variable {base : Driver obs} {i tag : Nat} {r : Pool obs}

def Linked (base : Driver obs) (x : Node obs) :=
  ∀ r, Tasks.Reachable base (Tasks.initial 10 x) (.running r) →
    ∀ i tag y, i ≠ 1 → r.tasks.read i = some (.live tag y) →
      tag = 14 ∧ y.aux 1 = some (.shared (.mutex 1)) ∧
      y.aux 2 = some (.shared (.atomic 2)) ∧
      ∃ rx tx n, Reading r.cells rx tx n ∧
        ∀ t, Tasks.Reachable base (.running r) (.running t) →
          ∃ a b k, Reading t.cells a b k ∧ rx ≤ a ∧ tx ≤ b ∧ n ≤ k

theorem values {l : Registry} {rx tx : Int} {n : Nat} (h : Reading l rx tx n) :
    Raw.Data.inRange .U64 rx = true ∧ Raw.Data.inRange .U64 tx = true ∧ tx ≤ rx ∧
    (EchoLock.stats rx tx).owners = [] ∧ (Rounds.residue n).owners = [] ∧
    AtomicWords.typed .U64 (Rounds.residue n) := by
  have valid := h.valid
  simp only [EchoLock.stats,EchoLock.statsValue,number,Bool.and_eq_true,decide_eq_true_eq] at valid
  refine ⟨valid.1.1,valid.1.2,valid.2,EchoLock.statsFree h.valid,EchoCounter.wordFree _,
    (n : Int) % (2:Int)^64,rfl,?_⟩
  rw [Raw.Full.rangeEq]
  exact ⟨Int.emod_nonneg _ (by decide),Int.emod_lt_of_pos _ (by decide)⟩

theorem linked (safe : Held base x) (frames : Workers.Frames.All p worker base x) :
    Linked base x := by
  intro t run i tag y other live
  obtain ⟨type,ledger⟩ := (frames t run i other).1 tag y live
  obtain ⟨phase,grows⟩ := safe.2 _ run
  rcases phase with only | ⟨a,b,n,both⟩
  · cases (only _ other).symm.trans live
  exact ⟨type,ledger.2.2.1,ledger.2.2.2.1,a,b,n,both,fun _ more => grows _ more _ _ _ both⟩

def After (bs : List UInt8) (p : Schema.Program) (drivers : Coverage.Drivers)
    (fid : Nat) :=
  ∀ (next : Nat) (input : Calls.Oracle) (b : Raw.Budget) (obs : Machine.Obs)
      world fuel oracle (tape : Machine.Tape obs),
    let a : HostReserve.VC.Input := ⟨fid,[],b,fuel,next,world,input⟩
    ∀ x, Dispatch.read bs (actual a oracle tape) = .handoff x →
      let m := Constructor.machine p b oracle (drivers obs a)
      fid = 10 ∧ Held m x ∧ Linked m x

theorem noHandoff (proof : Typed.Clock.Package.Main bs p [] drivers fid) :
    After bs p drivers fid := by
  obtain ⟨_,_,_,_,_,_,_,_,checked⟩ := proof
  intro next input b obs world fuel oracle tape a v hit
  have classified := ((checked next input).1 b obs world fuel oracle tape).2.1
  unfold Typed.Clock.Package.Classified at classified
  rw [hit] at classified
  exact False.elim (List.not_mem_nil classified.1)

theorem mixed (source : echo bs = some p) (words : ListenerFrames.check p = true)
    (accepted : Observation.accepts p = true) (ok : Publication.checked p worker slice = true)
    (proof : Typed.Clock.Package.Main bs p ids (Workers.Frames.scheduled p pick minimum slice worker) 10)
    (frames : Workers.Frames.After bs p (Workers.Frames.scheduled p pick minimum slice worker) 10 worker) :
    After bs p (Workers.Frames.scheduled p pick minimum slice worker) 10 := by
  obtain ⟨cert,_,_,_,slot,_,_,_,checked⟩ := proof
  obtain ⟨meaning,_⟩ := cert.2.1
  letI : Meaning := meaning
  intro next input b obs world fuel oracle tape a v hit
  have classified := ((checked next input).1 b obs world fuel oracle tape).2.1
  unfold Typed.Clock.Package.Classified at classified
  rw [hit] at classified
  obtain ⟨_,_,_,_,_,opening,inv,_⟩ := classified
  have deep := depth (a := a) source ok rfl rfl slot opening.depth hit
  have actualRows := (frames next input b obs world fuel oracle tape v hit).2
  have safe := liftedSource (a := a) (pick := pick) (minimum := minimum)
    source words accepted ok rfl rfl deep inv.cursor hit
  exact ⟨rfl,safe,linked safe actualRows⟩

#print axioms values
#print axioms linked
#print axioms noHandoff
#print axioms mixed
end SharedFrames
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
