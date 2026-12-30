import HostTypedMixedForced
import HostFlowDynamicAutomatic
import HostFlowDynamicPaid

/-! Functions outside the discovered task list have ordinary execution
    evidence, even when the package contains other unresolved task rows.
    This uses their independent generated obligations. -/
namespace Makoto.S1.Cooperative.Network.Typed.Mixed
open Schema Raw.Full Raw.Full.Goal HostLive
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open HostLive.StaticFlow.Dynamic Declared.Split Declared.Split.Plan
open HostReserve.VC (actual)
open HostReserve.VC.Bound (threshold)

set_option autoImplicit false
set_option maxHeartbeats 5700000
set_option maxRecDepth 8192

variable {bs : List UInt8} {p : Schema.Program} {R : Property}
    {ids : List Nat} {i next depth budget : Nat} {t : Packet}

def Outside (R : Property) (bs : List UInt8) (p : Schema.Program) (ids : List Nat) : Prop :=
  (∀ q, Raw.Represents bs q ↔ q = p) ∧ (∃ m, Goal.Follows p m) ∧
  ∀ m, Goal.Follows p m → ∀ next i, i ∉ ids → ∀ (f : Func) (code : Raw.Block),
    p.fns[i]? = some f → f.body = some code →
    ∀ args, Static.Admissible p f args → @Requires m p f args → ∀ input,
      (∀ (b : Raw.Budget) (obs : Machine.Obs) w fuel oracle (tape : Machine.Tape obs),
        let a := actual ⟨i,args,b,fuel,next,w,input⟩ oracle tape
        @Completed obs m R bs p a f ∨ Refused bs p a) ∧
      (f.mayDiverge = false → ∃ depth steps, ∀ b : Raw.Budget,
        depth ≤ b.depth → steps ≤ b.steps → ∀ (obs : Machine.Obs) w fuel, threshold b ≤ fuel →
        ∀ oracle (tape : Machine.Tape obs),
          @Completed obs m R bs p (actual ⟨i,args,b,fuel,next,w,input⟩ oracle tape) f)

theorem independent [m : Meaning] (law : Goal.Follows p m)
    (dec : Raw.decodeAll bs = some p) (ordered : Discharged.Valid p t)
    (left : Generated.remaining p = some ids) (outside : i ∉ ids)
    (drivers : Coverage.Drivers) : Coverage.Transcript.Row p next drivers i := by
  have routes := Generated.routes (drivers := drivers) dec ⟨m,law⟩ ordered left
  unfold Generated.remaining at left
  split at left
  · cases Option.some.inj left
    exact ((routes.mp (Plan.empty p drivers)).2 m law).2 next i
  simp only [Plan.inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Option.pure_def,Option.some.injEq] at left
  obtain ⟨_,groups,rfl⟩ := left
  intro f code idx body
  have clear : CallsToLeaf.pending p (discover p).groups i = false := by
    cases hit : CallsToLeaf.pending p (discover p).groups i with
    | false => rfl
    | true => exact False.elim (outside (List.mem_filter.mpr ⟨bodyIndex idx body,hit⟩))
  exact paid (drivers := drivers) law dec ordered groups clear f code idx body

theorem generated (runs : Realizes R)
    (ok : Generated.Automatic.check bs depth budget = some (p,t,ids))
    (goals : Generated.AllGoals p t) : Outside R bs p ids := by
  obtain ⟨dec,_,_,left⟩ := Generated.Automatic.accepted.mp ok
  obtain ⟨same,_,model,valid,_⟩ := Generated.Automatic.source ok
  refine ⟨same,model,?_⟩
  intro m eqs next i outside f code idx body args good pre input
  letI : Meaning := m
  have row := independent (next := next) eqs dec (valid.mp goals) left outside (fun obs _ => refusal obs)
  obtain ⟨safe,total⟩ := row f code idx body args good pre input
  constructor
  · intro b obs w fuel o rs
    by_cases depth : b.depth = 0
    · exact .inr (zero dec depth)
    obtain ⟨_,_,_,every⟩ := Coverage.sound dec (safe b (Nat.pos_of_ne_zero depth) obs w fuel)
    exact (ordinaryCase (Mixed.decide runs same (every o rs))).imp_right And.right
  intro must
  obtain ⟨d,s,done⟩ := total must
  refine ⟨d+1,s,?_⟩
  intro b deep long obs w fuel room o rs
  obtain ⟨_,_,_,every⟩ := Coverage.sound dec (done b (by omega) (by omega) long obs w fuel room)
  rcases ordinaryCase (Mixed.decide runs same (every o rs)) with yes|⟨bad,_⟩
  · exact yes
  · contradiction

theorem Outside.full (ok : Outside R bs p []) : Ordinary R bs p := by
  refine ⟨ok.1,ok.2.1,?_⟩
  intro m eqs next i f code idx body args good pre input
  obtain ⟨safe,total⟩ := ok.2.2 m eqs next i (by simp) f code idx body args good pre input
  refine ⟨fun b obs w fuel o rs => (safe b obs w fuel o rs).imp_right (fun h => ⟨rfl,h⟩),?_⟩
  intro must
  obtain ⟨d,s,done⟩ := total must
  exact ⟨d,s,fun b deep long obs w n room o rs => .inl (done b deep long obs w n room o rs)⟩

#print axioms independent
#print axioms generated
#print axioms Outside.full
end Makoto.S1.Cooperative.Network.Typed.Mixed
