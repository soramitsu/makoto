import HostGrantedReach
import HostMixedShutdownWindowsSource

/-! Reuse the same primary input, generated packet, source
    certificate and renewed service as the Windows reference proof.
    The ordinary source guarantee is unbounded. The separate shared
    heap guarantee is for the original Echo request through the
    specified number of dispatches. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant
open Schema Raw.Full Raw.Full.Goal Raw.Full.SharedHeap.Schedule.Lifetime
open Tasks.Selection.Terminal.Search
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 8192
open Coverage.Transcript (Certified)
open Coverage.Transcript.Startup Coverage.Transcript.ServiceRows
open Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint.Passage.Frontier
open ListenerSteps.Balance
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Offset
variable {bs base : List UInt8} {profile : String} {rows : List (List UInt8)}
    {p : Schema.Program} {packet : Packet} {s : Mutex.Chain}
    {depth budget minimum slice n extra : Nat} {pick : Profiles.Policy}

def drivers (p : Schema.Program) (pick : Profiles.Policy) (minimum slice : Nat) :=
  relative (Observation.family (reference p pick minimum slice Raw.EchoBudget.worker))

def installed (p : Schema.Program) (pick : Profiles.Policy) (minimum slice : Nat) :=
  drivers p pick minimum slice emptyObs root

def inspect (bs : List UInt8) (pick : Profiles.Policy)
    (minimum slice n extra : Nat) := do
  let (p,s) ← Entry.inspect bs
  guard (check p root.budget (installed p pick minimum slice) policy n
    (Tasks.initial 10 s.first.before) (fresh extra))
  return (p,s)

theorem inspected : inspect bs pick minimum slice n extra = some (p,s) ↔
    Entry.inspect bs = some (p,s) ∧
      check p root.budget (installed p pick minimum slice) policy n
        (Tasks.initial 10 s.first.before) (fresh extra) = true := by
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,Static.guarded]
  constructor
  · rintro ⟨_,_,read,_,ok,rfl,rfl⟩
    exact ⟨read,ok⟩
  exact fun ⟨read,ok⟩ => ⟨_,_,read,(),ok,rfl,rfl⟩

def Observed (bs : List UInt8) (p : Schema.Program) (d : Drivers) (s : Mutex.Chain)
    (n extra : Nat) :=
  ∀ o, Both o → Dispatch.read bs (Entry.original o) = .handoff s.first.before ∧
    Sweep.Window.Safe (machine p root.budget o (d emptyObs root)) policy o status n 10
      s.first.before (fresh extra)

theorem observed (read : Raw.decodeAll bs = some p)
    (ok : inspect bs pick minimum slice n extra = some (p,s)) :
    Observed bs p (drivers p pick minimum slice) s n extra := by
  obtain ⟨checked,pass⟩ := inspected.mp ok
  intro o both
  refine ⟨?_,protectedAt both pass⟩
  rw [Dispatch.splitRead read,((Entry.exercised checked).2 o).1]
  rfl

theorem source (read : WindowsPair.inspect bs depth budget slice = some (p,packet,[10]))
    (claims : Generated.AllGoals p packet)
    (ok : inspect bs pick minimum slice n extra = some (p,s)) :
    (∀ z, Raw.Represents bs z ↔ z = p) ∧ Coverage.Transcript.ServiceRows.generate p = some packet ∧
    (∃ m, Raw.Full.Goal.Follows p m) ∧ Coverage.Transcript.Certified bs p (drivers p pick minimum slice) ∧
    Observed bs p (drivers p pick minimum slice) s n extra := by
  obtain ⟨unique,generated,model,all⟩ := WindowsPair.correct read
  have dec := (Generated.Automatic.accepted.mp (WindowsPair.inspected.mp read).1).1
  exact ⟨unique,generated,model,all claims pick minimum,observed dec ok⟩

#print axioms inspected
#print axioms observed
#print axioms source
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant
