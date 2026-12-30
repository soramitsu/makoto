import HostFlowDynamicChainRun
import HostGateRun

/-! The checked byte retry loop has no uniform finite duration.
    Transfer its prefix safety and that of the enclosing entry
    without asking for the full package inventory. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Chain.Retry
open Schema Raw Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

def inspect (p : Schema.Program) (i : Nat) (rest : List Nat) : Bool :=
  selection p (i::rest) && Capacity.quiet p && GateRaw.Release.shapeOK p &&
    match i,rest with
    | 5,[8] => p.fns[5]?.any fun f =>
      f.mayDiverge && f.ensures.isEmpty && f.body.any (Ceiling.scan p 96 1)
    | 6,[5,8] => GateRaw.Entry.checkMain p &&
      p.fns[6]?.any fun f => f.body.any (Ceiling.scan p 96 2)
    | _,_ => false

variable [Meaning] {p : Schema.Program} {i : Nat} {rest : List Nat}

theorem result (ok : inspect p i rest = true) : GateCover.Result p i := by
  simp only [inspect,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨selected,quiet⟩,shape⟩,path⟩ := ok
  obtain ⟨f,g,sp,gp,d,hosts⟩ := GateRaw.Release.shape shape
  split at path <;> try contradiction
  · simp only [d.main,d.draw,Option.any_some,Bool.and_eq_true,List.isEmpty_iff] at path
    exact GateRun.drawSafe d hosts path.1.1 path.1.2 selected (by simp) quiet path.2
  obtain ⟨ready,upper⟩ := Bool.and_eq_true_iff.mp path
  obtain ⟨h,mp,main⟩ := GateRaw.Entry.shape d ready
  simp only [main.main,main.body,Option.any_some] at upper
  exact GateRun.mainSafe d main hosts selected (by simp) quiet upper

/-- For a function that promises termination the deadline must pay
    for all three resources. Safety alone suffices only when the
    declaration permits divergence. -/
theorem execution (run : GateCover.Result p i) : Execution [i] p := by
  intro j inside f code fn body args good pre input
  cases List.mem_singleton.mp inside
  obtain ⟨d,s,n,_,done⟩ := run f code fn body args good pre
  refine ⟨fun obs w b depth fuel => done input obs w b depth true fuel (by simp),
    fun finite => ⟨d+s+n,?_⟩⟩
  intro b depth steps obs w fuel enough
  exact done input obs w b (by omega) false fuel (fun _ => ⟨finite,by omega,by omega,by omega⟩)

theorem allocation (decl : HostReserve.Bridge.declarations p = true)
    (ok : inspect p i rest = true) (cursor : Nat) :
    HostReserve.VC.Package.slot HostReserve.VC.Bound.verified p cursor i :=
  liftRow decl (execution (result ok)) cursor

#print axioms result
#print axioms execution
#print axioms allocation
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Chain.Retry
