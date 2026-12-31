import HostSettlementContinue
import HostFlowDynamicRankedRows

/-! Use a projected scheduler proof only where it is needed. Both
    the allowance for resource limits on small budgets and the
    uniform threshold for total bodies are inherited from the
    package judgment. No change to the generated claims is needed. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected
open Schema Raw.Full Raw.Full.Goal Raw.Full.SharedHeap.Schedule.Lifetime
open Tasks.Selection.Terminal.Search
open HostReserve.VC (actual snapshot attach boot)
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {bs : List UInt8} {obs : Machine.Obs}
    {input : HostReserve.VC.Input} {c : Raw.Config Raw.Window} {t : Store}
    {a : HostBox.Request obs} {o : Heap.Oracle} {rs : Machine.Tape obs} {q : Node obs}
    {rest : Driver obs} {rates : Nat → Nat} {limit : Bool} {n : Nat}
    {policy : Sweep.Policy (Node obs) Raw.Full.Value} {heap : SharedHeap.State}
    {answers : Bounded.Responses obs} {test : Raw.Full.Value → Bool}

open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open HostReserve.VC.Bound (threshold)
open Coverage.Transcript.ServiceRows
open Ukehi

variable {ids : List Nat} {drivers : Drivers} {packet : Packet}
    {depth budget : Nat} {profile : String} {base : List UInt8} {rows : List (List UInt8)}

def Check [Meaning] (p : Schema.Program) (input : HostReserve.VC.Input)
    (f : Func) (rest : Driver obs) (limit : Bool) :=
  Coverage.Check p input f rest limit ∨ ∃ test, Goal p input f rest limit test

theorem valid [Meaning] (read : Raw.decodeAll bs = some p)
    (checked : Check p input f rest limit) : Valid bs p input f rest limit := by
  rcases checked with prior|⟨_,goal⟩
  · exact Coverage.sound read prior
  · exact (sound read goal).1

def Remaining (p : Schema.Program) (ids : List Nat) (drivers : Drivers) :=
  ∀ m, Raw.Full.Goal.Follows p m → ∀ next, ∀ i ∈ ids,
    ∀ (f : Func) (code : Raw.Block), p.fns[i]? = some f → f.body = some code →
      ∀ args, Static.Admissible p f args → @Requires m p f args → ∀ input,
        (∀ (b : Raw.Budget), 0 < b.depth → ∀ obs w fuel,
          let a : HostReserve.VC.Input := ⟨i,args,b,fuel,next,w,input⟩
          @Check obs m p a f (drivers obs a) true) ∧
        (f.mayDiverge = false → ∃ depth steps, ∀ b : Raw.Budget,
          0 < b.depth → depth ≤ b.depth → steps ≤ b.steps → ∀ obs w fuel, threshold b ≤ fuel →
          let a : HostReserve.VC.Input := ⟨i,args,b,fuel,next,w,input⟩
          @Check obs m p a f (drivers obs a) false)

theorem previous (old : HostLive.StaticFlow.Dynamic.Declared.Split.Plan.Pending p ids drivers) : Remaining p ids drivers := by
  intro m law next i mem fn code idx body args admissible pre input
  obtain ⟨safe,total⟩ := old m law next i mem fn code idx body args admissible pre input
  refine ⟨fun b pos seen w k => .inl (safe b pos seen w k),?_⟩
  intro must
  obtain ⟨d,s,done⟩ := total must
  exact ⟨d,s,fun b pos deep long seen w k room => .inl (done b pos deep long seen w k room)⟩

theorem selected (read : Raw.decodeAll bs = some p) (left : Remaining p ids drivers) :
    Generated.Selected bs p ids drivers := by
  intro m law next i mem fn code idx body args admissible pre input
  letI : Meaning := m
  obtain ⟨safe,total⟩ := left m law next i mem fn code idx body args admissible pre input
  refine ⟨fun b pos seen w k => valid read (safe b pos seen w k),?_⟩
  intro must
  obtain ⟨d,s,done⟩ := total must
  exact ⟨d,s,fun b pos deep long seen w k room => valid read (done b pos deep long seen w k room)⟩

theorem source (ok : Generated.Automatic.check bs depth budget = some (p,packet,ids))
    (claims : Generated.AllGoals p packet) (left : Remaining p ids drivers) :
    Coverage.Transcript.Certified bs p drivers :=
  (Generated.Automatic.selected ok claims).mp
    (selected (Generated.Automatic.accepted.mp ok).1 left)

theorem replay (ok : Generated.Automatic.replay bs profile base rows depth budget =
      some (p,packet,ids)) (left : Remaining p ids drivers) :
    Coverage.Transcript.Certified bs p drivers :=
  (Generated.Automatic.replaySelected ok).mp
    (selected (Generated.Automatic.accepted.mp (Generated.Automatic.rechecked.mp ok).1).1 left)

#print axioms valid
#print axioms previous
#print axioms selected
#print axioms source
#print axioms replay
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected
