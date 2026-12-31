import HostTypedMixedReplay
import HostTypedMixedRows
namespace Makoto.S1.Cooperative.Network.Typed
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open Raw.Full Raw.Full.Goal HostLive
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostReserve.VC (actual)
open HostReserve.VC.Bound (threshold)

variable {p : Schema.Program} {bs : List UInt8} {t : Packet}
    {ids : List Nat} {depth budget : Nat}

/-- Sufficient resources depend on the ordinary function and its inputs,
    never on the host, allocation oracle, scheduler or observed replies. -/
def Runs (bs : List UInt8) (p : Schema.Program) (ids : List Nat) :=
  (∀ q, Raw.Represents bs q ↔ q = p) ∧ (∃ m, Goal.Follows p m) ∧
  ∀ m, Goal.Follows p m → ∀ next i, i ∉ ids → ∀ (f : Func) (code : Raw.Block),
    p.fns[i]? = some f → f.body = some code →
    ∀ args, Static.Admissible p f args → @Requires m p f args → ∀ input,
      (∀ (b : Raw.Budget) (obs : Machine.Obs) w fuel oracle (tape : Machine.Tape obs),
        @Ordinary obs m bs p (actual ⟨i,args,b,fuel,next,w,input⟩ oracle tape) f) ∧
      (f.mayDiverge = false → ∃ d s, ∀ b : Raw.Budget,
        d ≤ b.depth → s ≤ b.steps → ∀ (obs : Machine.Obs) w fuel, threshold b ≤ fuel →
        ∀ oracle (tape : Machine.Tape obs),
          @Returned obs m bs p (actual ⟨i,args,b,fuel,next,w,input⟩ oracle tape) f)

theorem checkedRuns (pass : noTimers p = true)
    (ok : Mixed.Outside (@MixedReplay) bs p ids) : Runs bs p ids := by
  refine ⟨ok.1,ok.2.1,?_⟩
  intro m eqs next i free f code index body args good pre input
  letI : Meaning := m
  obtain ⟨safe,total⟩ := ok.2.2 m eqs next i free f code index body args good pre input
  constructor
  · intro b obs w fuel oracle tape
    exact (safe b obs w fuel oracle tape).imp (finishedHost pass) (limitedHost pass)
  intro must
  obtain ⟨d,s,all⟩ := total must
  exact ⟨d,s,fun b deep long obs w fuel room oracle tape =>
    finishedHost pass (all b deep long obs w fuel room oracle tape)⟩

theorem generatedRuns (ok : Generated.Automatic.check bs depth budget = some (p,t,ids))
    (pass : noTimers p = true) (goals : Generated.AllGoals p t) : Runs bs p ids :=
  checkedRuns pass (Mixed.generated realizes ok goals)

#print axioms checkedRuns
#print axioms generatedRuns
end Makoto.S1.Cooperative.Network.Typed
