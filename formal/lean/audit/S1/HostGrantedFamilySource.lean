import HostGrantedFamilyTrail
import HostGrantedRelease

/-! Bind the same reference service and confirmed handoff to the
    paired source proof. Executable trajectories need no inductive
    hypothesis. For all schedules, the additional premise is precisely
    the lifecycle invariant over scheduler frames. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family
open Schema Raw.Full Raw.Full.Goal Raw.Full.SharedHeap.Schedule.Lifetime
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
open Raw.Full.SharedHeap.Schedule
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 8192

variable {i j h k extra : Nat} {side : Bool} {jobs : List Nat} {r t u : Mutex.Table}
    {q w : Mutex.Start} {m : Mutex.Machine} {o : Heap.Oracle}

open Coverage.Transcript (Certified)
open Coverage.Transcript.Startup Coverage.Transcript.ServiceRows
open Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint.Passage.Frontier
open ListenerSteps.Balance
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Offset
variable {bs base : List UInt8} {profile : String} {rows : List (List UInt8)}
    {p : Schema.Program} {packet : Packet} {s : Mutex.Chain}
    {depth budget minimum slice : Nat} {pick : Profiles.Policy}

open NativeProof EvidenceReplay Ukehi Generated

variable {ds : Choices} {xf yf : Bytes} {xs ys : List Bytes} {left right : Ofuda.Header}

def system (p : Schema.Program) (pick : Profiles.Policy) (minimum slice : Nat) (o : Heap.Oracle) :=
  machine p root.budget o (installed p pick minimum slice)

def inspect (bs : List UInt8) (pick : Profiles.Policy) (minimum slice : Nat)
    (o : Heap.Oracle) (ds : Choices) := do
  let (p,s) ← Entry.inspect bs
  guard (o 0 && o 1)
  let t ← run (system p pick minimum slice o) s.first.before ds
  return (p,s,t)

theorem inspected (ok : inspect bs pick minimum slice o ds = some (p,s,t)) :
    Entry.inspect bs = some (p,s) ∧ Both o ∧
    run (system p pick minimum slice o) s.first.before ds = some t := by
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,Static.guarded,Bool.and_eq_true] at ok
  obtain ⟨_,_,hit,_,both,_,ran,rfl,rfl,rfl⟩ := ok
  exact ⟨hit,both,ran⟩

theorem replay (ok : inspect bs pick minimum slice o ds = some (p,s,t)) :
    (∀ z, Raw.Represents bs z ↔ z = p) ∧
      Tasks.Reachable (system p pick minimum slice o) (Tasks.initial 10 s.first.before)
        (.running t) ∧ RecordedAt (system p pick minimum slice o) o s.first.before t := by
  obtain ⟨hit,both,ran⟩ := inspected ok
  exact ⟨(Entry.exercised hit).1,interpreted ran both⟩

def Agreed (bs : List UInt8) (p : Schema.Program) (pick : Profiles.Policy) (minimum slice : Nat)
    (o : Heap.Oracle) (s : Mutex.Chain) :=
  Coverage.Transcript.Certified bs p (drivers p pick minimum slice) ∧
    Dispatch.read bs (Entry.original o) = .handoff s.first.before

theorem agreed (ok : WindowsPair.qualify bs xf xs yf ys depth budget slice =
      some (p,packet,[10],left,right)) (hit : Entry.inspect bs = some (p,s)) :
    Agreed bs p pick minimum slice o s := by
  obtain ⟨read,goals⟩ := WindowsPair.fromPair ok
  have dec := (Generated.Automatic.accepted.mp (WindowsPair.inspected.mp read).1).1
  refine ⟨(WindowsPair.correct read).2.2.2 goals pick minimum,?_⟩
  rw [Dispatch.splitRead dec,((Entry.exercised hit).2 o).1]
  rfl

theorem paired (ok : WindowsPair.qualify bs xf xs yf ys depth budget slice =
      some (p,packet,[10],left,right))
    (hit : inspect bs pick minimum slice o ds = some (p,s,t)) :
    Agreed bs p pick minimum slice o s ∧
      RecordedAt (system p pick minimum slice o) o s.first.before t :=
  ⟨agreed ok (inspected hit).1,(replay hit).2.2⟩

theorem schedules (ok : WindowsPair.qualify bs xf xs yf ys depth budget slice =
      some (p,packet,[10],left,right))
    (hit : Entry.inspect bs = some (p,s)) (both : Both o)
    (start : setup (system p pick minimum slice o) s.first.before = some r)
    (law : Stable (system p pick minimum slice o) r) :
    Agreed bs p pick minimum slice o s ∧
    ∀ t, Tasks.Reachable (system p pick minimum slice o) (.running r) (.running t) →
      RecordedAt (system p pick minimum slice o) o s.first.before t :=
  ⟨agreed ok hit,every start both law⟩

#print axioms inspected
#print axioms replay
#print axioms agreed
#print axioms paired
#print axioms schedules
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family
