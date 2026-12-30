import HostTypedCarrierClosed
import HostTypedFramedSource
import HostTypedMeaningPublished

/-! No platform-supplied list or semantic function is an input to
    this source rule. Check variables and quantifier domains in all
    hypotheses as well as in conclusions and closed examples. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Mutex.Accept.Continuous
namespace Passage.Frontier.ListenerSteps.Balance
open Offset ServiceRows ServiceRows.Discharged.Binding QuestionText
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Generated
open NativeProof EvidenceReplay Ukehi
open Makoto.S1.Cooperative Makoto.S1.Cooperative.Network

namespace WindowsPair
variable {bs xf yf prelude : Bytes} {xs ys : List Bytes} {p : Schema.Program}
    {depth budget slice n fid : Nat} {t : Packet} {ids : List Nat} {x y : Ofuda.Files.Ledger}

open Raw.Full.Goal.WindowsMeaning
variable {r : Table}

def scopeCheck (p : Schema.Program) (t : Packet) : Bool :=
  (Carriers.rows t).all (Carriers.Scope.valid p 64)

def Independent (p : Schema.Program) (t : Packet) : Prop :=
  ∀ c ∈ Carriers.rows t, ∀ term ∈ Carriers.Scope.terms c,
    (∀ ty ∈ Carriers.Scope.quantified term, ∃ d, Fit p false ty d) ∧
    ∀ (m : Meaning) (ρ σ : Valuation), (∀ v ∈ Carriers.variables c, ρ v.name = σ v.name) →
      @Term.sem m p term ρ = @Term.sem m p term σ

theorem independent (ok : scopeCheck p t = true) : Independent p t := by
  intro c mem term used
  have valid := List.all_eq_true.mp ok c mem
  refine ⟨fun _ occurs => Carriers.Scope.available valid used occurs,?_⟩
  intro m ρ σ same
  letI : Meaning := m
  exact Carriers.Scope.closed valid same used

def program (bs : Bytes) (depth budget n : Nat) :
    Option (Schema.Program × Packet × List Nat × Nat × Table) := do
  let (p,t,ids,i) ← framed bs depth budget n
  let (_,_,r) ← WindowsMeaning.Bounded.check bs
  guard (scopeCheck p t)
  return (p,t,ids,i,r)

theorem programIff :
    program bs depth budget n = some (p,t,ids,fid,r) ↔
    framed bs depth budget n = some (p,t,ids,fid) ∧
    WindowsMeaning.Bounded.check bs = some (p,t,r) ∧ scopeCheck p t = true := by
  simp only [program,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Static.guarded,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨_,_,_,_,entry,q,u,_,meaning,_,scope,rfl,rfl,rfl,rfl,rfl⟩
    obtain ⟨same,made,_⟩ := framedSource entry
    obtain ⟨read,gen,_⟩ := WindowsMeaning.Bounded.inspected meaning
    cases (same q).mp (Raw.represents (WindowsMeaning.inspected read).1)
    cases Option.some.inj (made.symm.trans gen)
    exact ⟨entry,meaning,scope⟩
  rintro ⟨entry,meaning,scope⟩
  exact ⟨_,_,_,_,entry,_,_,_,meaning,(),scope,rfl,rfl,rfl,rfl,rfl⟩

theorem programSource (ok : program bs depth budget n = some (p,t,ids,fid,r)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧
    p.entry = some fid ∧ ServiceRows.generate p = some t ∧
    (∃ m, Goal.Follows p m) ∧ Independent p t ∧
    (Generated.AllGoals p t → WindowsMeaning.Bounded.Exact p r t ∧
      FramesCorrect bs p ids fid) := by
  obtain ⟨entry,meaning,scope⟩ := programIff.mp ok
  obtain ⟨same,made,model,index,_,proof⟩ := framedSource entry
  exact ⟨same,index,made,model,independent scope,
    fun all => ⟨WindowsMeaning.Bounded.transferred meaning all,proof all⟩⟩

#print axioms independent
#print axioms programIff
#print axioms programSource
end WindowsPair
end Passage.Frontier.ListenerSteps.Balance
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
