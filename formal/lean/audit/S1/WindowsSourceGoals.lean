import HostProjectedAllPostsScan
import DataArithmeticInstances

/-! The source pass has no proof search parameter. It regenerates the
    public packet and discharges the local lemma instantiations against
    the actual definitions. Every public position keeps its original
    domain, including arbitrary list values. -/
namespace Makoto.S1.WindowsSource
open Schema Raw.Full Raw.Full.Goal
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText Ukehi
open Coverage.Transcript.Startup
open Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Passage.Frontier.ListenerSteps.Balance
open WindowsPair WindowsMeaning Carriers Carriers.Live
open NativeProof EvidenceReplay
open Erased.Interleaved.Table.Compound.Recursive
open HostReserve.Projected
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {bs : List UInt8} {p : Schema.Program} {t : Packet} {ids : List Nat} {fid : Nat}
    {r : WindowsMeaning.Table}

def AllGoals (p : Schema.Program) (t : Packet) :=
  ∀ m, Follows p m → ∀ c ∈ published t, TrueFor m p c

def Supported (p : Schema.Program) (t : Packet) (ids : List Nat) (fid : Nat) :=
  AllPosts.scan p ids && Arithmetic.Instances.localLaws p t &&
    decide (ids = [] ∨ (ids = [10] ∧ fid = 10))

def translate (bs : List UInt8) := do
  let (p,t,ids,fid,r) ← program bs 2 108 64
  guard (Evaluations.calls p r ids && (Specifications.Demands.Typed.Roots.check bs ids).isSome &&
    Supported p t ids fid)
  return (p,t,ids,fid,r)

theorem translation : translate bs = some (p,t,ids,fid,r) ↔
    program bs 2 108 64 = some (p,t,ids,fid,r) ∧
    Evaluations.calls p r ids = true ∧
    (Specifications.Demands.Typed.Roots.check bs ids).isSome = true ∧
    Supported p t ids fid = true := by
  simp only [translate,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,Bool.and_eq_true]
  constructor
  · rintro ⟨_,_,_,_,_,read,_,⟨⟨calls,roots⟩,ok⟩,rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨read,calls,roots,ok⟩
  rintro ⟨read,calls,roots,ok⟩
  exact ⟨_,_,_,_,_,read,(),⟨⟨calls,roots⟩,ok⟩,rfl,rfl,rfl,rfl,rfl⟩

theorem sufficesFor (ok : Arithmetic.Instances.localLaws p t = true) :
    AllGoals p t ↔ Complete p t := by
  constructor
  · intro goals m laws c mem
    rcases List.mem_append.mp mem with own | localRow
    · exact goals m laws _ own
    obtain ⟨g,hit,rfl⟩ := List.mem_map.mp localRow
    exact Arithmetic.Instances.validated ok hit laws
  exact fun all m laws c mem => all m laws c (List.mem_append_left _ mem)

theorem obligations (read : translate bs = some (p,t,ids,fid,r)) (goals : AllGoals p t) :
    AllPosts.Judgment bs p t ids fid r ∧ (ids = [] ∨ (ids = [10] ∧ fid = 10)) := by
  obtain ⟨source,calls,roots,scope⟩ := translation.mp read
  simp only [Supported,Bool.and_eq_true,decide_eq_true_eq] at scope
  exact ⟨⟨⟨source,calls,roots,(sufficesFor scope.1.2).mp goals⟩,scope.1.1⟩,scope.2⟩

#print axioms translation
#print axioms sufficesFor
#print axioms obligations
end Makoto.S1.WindowsSource
