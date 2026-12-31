import HostFlowDynamicPushContracts
import HostHeapDepthEntry

/-! Replay both decisions at each allocation site. The existing finite
    input theorem streams the complete product of the parameter domains.
    From one checked rectangle the depth theorem recovers all budgets. -/
namespace Makoto.S1.HostReserve.VC.PushAudit
open Schema Raw Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192
open Bounded

variable {p : Schema.Program} {f : Func} {a : Input} {obs : HostBox.Obs}
  {k i : Nat} {args : List Full.Value} {b : Budget} {bytes : List UInt8}

def trial (p : Schema.Program) (a : Input) (k : Nat) :=
  program p (initial a) (fun _ _ => []) false (fun _ g => post (postcondition p g a.args k))

theorem generated [Raw.Full.Goal.Meaning] (shut : closed p = true) (ok : trial p a k = true) :
    Package.goals p a obs false (Package.promises a.args) := by
  simp only [trial,program,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨ok.1,?_⟩
  have run := ok.2
  split at run <;> try contradiction
  rename_i g z idx first
  split at run <;> try contradiction
  rename_i store prepared
  refine ⟨g,z,store,idx,first,prepared,?_⟩
  have all := VC.checked (replay (x := ⟨a.next,a.world,a.input⟩) (other := obs) shut run)
  apply VC.every.mpr
  intro oracle tape
  have fine := VC.every.mp all oracle tape
  unfold fixed at fine ⊢
  change VC.accept false (holds (post (postcondition p g a.args k)))
    (drive machine (HostReserve.engine obs oracle) p g a.budget (Bound.threshold a.budget) z
      (attach (boot (Bound.atFuel a (Bound.threshold a.budget)) g store) tape)) at fine
  change VC.accept false (Bound.visiblePost (Package.promises a.args) p g)
    (drive machine (HostReserve.engine obs oracle) p g a.budget (Bound.threshold a.budget) z
      (attach (boot (Bound.atFuel a (Bound.threshold a.budget)) g store) tape))
  cases done : drive machine (HostReserve.engine obs oracle) p g a.budget (Bound.threshold a.budget) z
      (attach (boot (Bound.atFuel a (Bound.threshold a.budget)) g store) tape) with
  | rejected => rw [done] at fine; exact fine
  | success out =>
    rw [done] at fine
    exact source out.memory.host.calls.live.store fine


def sample (p : Schema.Program) (b : Budget) (k i : Nat) (args : List Full.Value) :=
  trial p ⟨i,args,b,0,0,Effects.World.finite [],Calls.noInput⟩ k

def rows (p : Schema.Program) (b : Budget) (k : Nat) :=
  p.fns.zipIdx.all fun (f,i) => f.body.isNone || each f 0 f.params.length (sample p b k i)

theorem goals [Meaning] (decl : Bridge.declarations p = true)
    (hosts : GateRaw.Drive.bodyless p = true) (shut : closed p = true)
    (ok : rows p b k = true) (next : Nat) : Package.AllGoals p next := by
  intro i f code idx fn args good _ input
  have pass := List.all_eq_true.mp ok (f,i) (List.mk_mem_zipIdx_iff_getElem?.mpr idx)
  simp only [fn,Option.isNone_some,Bool.false_or] at pass
  have proof (world : Effects.World) (obs : HostBox.Obs) :
      Package.goals p ⟨i,args,b,0,next,world,input⟩ obs false (Package.promises args) :=
    generated shut (exhaustive good pass)
  have rectangle (obs : HostBox.Obs) (world : Effects.World) (r : Budget) (pos : 0 < r.depth) :=
    Depth.rectangle decl hosts (Depth.promises args) (proof world obs) r pos
  constructor
  · intro r pos obs world
    exact Bound.exactCheck.mpr (rectangle obs world r pos).1
  · intro _
    refine ⟨b.depth,b.steps,?_⟩
    intro r pos depth time obs world
    exact Bound.exactCheck.mpr ((rectangle obs world r pos).2 depth time)

#print axioms generated
#print axioms goals
end Makoto.S1.HostReserve.VC.PushAudit
