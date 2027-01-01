import HostTypedMixedSuffix

/-! A replacement preserves the depth and step bounds for each total body.
    For a service with empty postconditions it suffices to prove progress and
    absence of faults on the actual scheduler suffixes. -/
namespace Makoto.S1.Cooperative.Network.Typed.Mixed
open Schema Raw.Full Raw.Full.Goal HostLive
open HostLive.StaticFlow.CellStep Constructor Constructor.Entry
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.Startup

set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

variable {bs : List UInt8} {p : Schema.Program} {base drivers : Coverage.Drivers}
    {R : Property}

theorem replaceTable [m : Meaning] (dec : Raw.decodeAll bs = some p)
    (scope : Services bs p) (jobs : Suffixes bs p drivers) (law : Goal.Follows p m)
    {next : Nat} (old : Coverage.Correct bs p next base) :
    Coverage.Correct bs p next drivers := by
  intro i f code idx body args good pre input
  obtain ⟨safe,total⟩ := old i f code idx body args good pre input
  constructor
  · intro b pos obs w fuel
    exact replaceValid (base := base) dec scope jobs law idx body good pre
      (by simp) (safe b pos obs w fuel)
  intro must
  obtain ⟨d,s,done⟩ := total must
  refine ⟨d,s,?_⟩
  intro b pos deep long obs w fuel room
  exact replaceValid (base := base) dec scope jobs law idx body good pre
    (fun _ => must) (done b pos deep long obs w fuel room)

theorem replacement (runs : Realizes R) (dec : Raw.decodeAll bs = some p)
    (scope : Services bs p) (source : Coverage.Transcript.Certified bs p base) :
    Certified R bs p drivers ↔ Suffixes bs p drivers := by
  refine ⟨Certified.handoffs dec,?_⟩
  intro jobs
  apply certified runs dec
  refine ⟨source.1,source.2.1,?_⟩
  intro m law
  letI : Meaning := m
  obtain ⟨decl,table⟩ := source.2.2 m law
  exact ⟨decl,fun n => replaceTable dec scope jobs law (table n)⟩

def Live (bs : List UInt8) (p : Schema.Program) (drivers : Coverage.Drivers) : Prop :=
  ∀ m, Goal.Follows p m → ∀ (obs : Machine.Obs) (a : HostBox.Request obs) (f : Func)
    (q : Node obs), @Switch obs m bs p a f q →
      let d := Constructor.machine p a.budget a.oracle (drivers obs (inputOf a))
      After d (Tasks.initial a.fid q) (JobSafe d)

def Unconstrained (bs : List UInt8) (p : Schema.Program) : Prop :=
  ∀ m, Goal.Follows p m → ∀ (obs : Machine.Obs) (a : HostBox.Request obs) (f : Func)
    (q : Node obs), @Switch obs m bs p a f q → f.ensures = []

theorem progressIff (empty : Unconstrained bs p) :
    Suffixes bs p drivers ↔ Live bs p drivers := by
  constructor
  · intro all m law obs a f q event
    dsimp only
    intro z path
    letI : Meaning := m
    exact (progress (a := a) (p := p) (rest := drivers obs (inputOf a))
      (empty m law obs a f q event)).mp (all m law obs a f q event z path)
  · intro all m law obs a f q event
    dsimp only
    intro z path
    letI : Meaning := m
    exact (progress (a := a) (p := p) (rest := drivers obs (inputOf a))
      (empty m law obs a f q event)).mpr (all m law obs a f q event z path)

#print axioms replaceTable
#print axioms replacement
#print axioms progressIff
end Makoto.S1.Cooperative.Network.Typed.Mixed
