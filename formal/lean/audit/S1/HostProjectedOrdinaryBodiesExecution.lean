import HostProjectedOrdinaryBodiesResult

/-! Check the caller before requesting an execution. Preserve
    a precise stop at a failed clause, and the resource and completion
    alternatives for every valid call, including every host tape. -/
namespace Makoto.S1.HostReserve.Projected.OrdinaryBodies
open Schema Raw.Full HostLive.StaticFlow
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows
open Discharged.Binding
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {gs : List Goal.Obligation}
    {i : Nat} {bytes : List UInt8} {code : Raw.Block} {args : List Raw.Full.Value} {m : Goal.Meaning}
    {ids : List Nat} {t : Packet} {fid : Nat} {table : Goal.WindowsMeaning.Table}
open Goal.WindowsMeaning Goal.Carriers Goal.Carriers.Live
open Cooperative.Network
open Coverage.Transcript.Startup
open Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Passage.Frontier.ListenerSteps.Balance.WindowsPair

open HostReserve.VC (actual)
open HostReserve.VC.Bound (threshold)

def Executions [m : Goal.Meaning] (bytes : List UInt8) (p : Schema.Program)
    (table : Table) (i : Nat) (f : Func) (args : List Raw.Full.Value) :=
  ∀ next input,
    (∀ (b : Raw.Budget) (obs : HostLive.Machine.Obs) w fuel oracle tape,
      let a := actual (obs := obs) ⟨i,args,b,fuel,next,w,input⟩ oracle tape
      Success bytes p table f a ∨ Typed.Mixed.Refused bytes p a) ∧
    (f.mayDiverge = false → ∃ depth steps, ∀ b : Raw.Budget,
      depth ≤ b.depth → steps ≤ b.steps →
        ∀ (obs : HostLive.Machine.Obs) w fuel, threshold b ≤ fuel →
          ∀ oracle tape, Success bytes p table f
            (actual (obs := obs) ⟨i,args,b,fuel,next,w,input⟩ oracle tape))

def Decision [m : Goal.Meaning] (bytes : List UInt8) (p : Schema.Program)
    (table : Table) (i : Nat) (f : Func) (args : List Raw.Full.Value) :=
  let model := interpretation p table
  let initial := Specifications.Bounds.before args
  (¬Refinements.Precondition model p f args ∧
    ∃ j v, Exposed.Stop p model initial f.requires j v) ∨
  (Exposed.Pass p model initial f.requires ∧ Refinements.Precondition model p f args ∧
    Refinements.Precondition m p f args ∧
    (∀ c ∈ f.requires, Specifications.Demands.Typed.Roots.Starts p m initial c.prop) ∧
    @Executions m bytes p table i f args)

theorem decision (ok : AllPosts.verify bytes = some (p,t,ids,fid,table))
    (rules : Transports p table m) (free : i ∉ ids)
    (idx : p.fns[i]? = some f) (has : f.body = some code)
    (good : Static.Admissible p f args) (short : Goal.Within p f args) :
    @Decision m bytes p table i f args := by
  letI := m
  have live := (AllPosts.checked.mp ok).1
  have boundary := (entry live).1 i f code args idx has good short
  by_cases pre : Refinements.Precondition (interpretation p table) p f args
  case neg => exact .inl ⟨pre,boundary.2.mp pre⟩
  have needs := rules.2 i f code args idx has pre
  obtain ⟨_,_,_,_,_,_,_,_,roots,_⟩ := Goal.Carriers.Live.package live
  refine .inr ⟨boundary.1.mp pre,pre,needs,?_,?_⟩
  · exact fun _ mem => Specifications.Demands.Typed.Roots.precondition roots idx has good needs mem
  intro next input
  obtain ⟨safe,total⟩ := (AllPosts.outside live).2.2 m rules.1 next i free f code idx has args
    good (Refinements.pre needs) input
  constructor
  · intro b obs w fuel oracle tape
    rcases safe b obs w fuel oracle tape with done | limit
    · exact .inl (finish ok rules idx has good pre done)
    exact .inr limit
  intro finite
  obtain ⟨d,s,complete⟩ := total finite
  exact ⟨d,s,fun b deep long obs w fuel room oracle tape =>
    finish ok rules idx has good pre (complete b deep long obs w fuel room oracle tape)⟩

#print axioms decision
end Makoto.S1.HostReserve.Projected.OrdinaryBodies
