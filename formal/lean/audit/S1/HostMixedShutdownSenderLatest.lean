import HostMixedShutdownWorkerRoundCharged

/-! Only the checked send primitive advances the sender's
    world. Ordinary instructions preserve its last effect. -/
namespace Makoto.S1.Raw.EchoBudget.Guards.SendLoop
open Schema Raw.Full Raw.Full.Goal
open HostLive.StaticFlow.CellStep
open Mutex.Accept
open WorkerTurn (Mem)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {g f : Func} {x y z : Tag}
    {s t : Store} {m u : Mem} {a : Advice} {b : Budget}
    {k : StmtKind} {i j n len : Nat} {sp : Span} {d e : Full.Change}
    {h r : Watch} {c v : Config Block} {xs ys body : Raw.Block}
    {tail : Spine Block} {l : Loop}
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Continuous.Duration.SharedEntry.Walk.Rounds (Charged)
variable {msg : HostLive.Machine.Change emptyObs}

def network (p : Schema.Program) :=
  p.fns[30]?.any fun fn =>
    match fn.intrinsic with
    | some (.Host .Send) => true
    | _ => false

def recent (m : Mem) := Charged ⟨m.world,m.tape⟩

theorem localRecent {res : Except Full.Fault Calls.Change}
    (ok : recent m) (hit : HostLive.Machine.ordinary m res = .ok msg) : recent msg.data := by
  cases res with
  | error => contradiction
  | ok result => cases hit;exact ok

theorem hostRecent {args : List Schema.Arg} (net : network p = true) (ok : recent m)
    (hit : HostLive.Machine.perform p m (.Call (some 7) (.Fn 30) args []) = .ok msg) :
    recent msg.data := by
  unfold HostLive.Machine.perform at hit
  split at hit
  · split at hit <;> try contradiction
    rename_i g call check
    split at hit <;> try contradiction
    rename_i out world done
    cases hit
    have prep := (HostLive.Machine.checked check).2.1
    have ready := HostLive.prepared prep
    obtain ⟨actual,eq,_⟩ := ready.arguments
    have who : call.callee = 30 := by
      simp only [StmtKind.Call.injEq,Callee.Fn.injEq] at eq
      exact eq.2.1.symm
    obtain ⟨f,slot,shape,_⟩ := ready.signature
    rw [who] at slot
    have sig := (HostSignatures.bodyless shape).1
    simp only [network,slot,Option.any_some,sig] at net
    have op : call.op = .Send := by cases h : call.op <;> rw [h] at net <;> first | rfl | contradiction
    have worldEq := ((HostLive.completed prep).mp done).2.2
    change Charged ⟨world,HostLive.Machine.tail m.tape⟩
    rw [worldEq,HostLive.Site.call,op]
    exact ⟨⟨m.world,m.tape⟩,rfl,rfl⟩
  exact localRecent ok hit

theorem updated (net : network p = true) (ok : recent m)
    (hit : effectAt source Continuous.eng p g m c.live.stack = .ok msg)
    (shape : Stack x c.live.stack) : recent msg.data := by
  generalize atOp : c.live.stack = stack at hit shape
  cases shape with
  | done => contradiction
  | top | body => cases hit;exact ok
  | head => exact localRecent ok hit
  | next code rest =>
    cases code with
    | nil => cases hit;exact ok
    | host => exact hostRecent net ok hit
    | @next _ _ _ kind _ _ _ lin =>
      cases kind <;> try contradiction
      all_goals exact localRecent ok hit
    | branch | loop | ret => exact localRecent ok hit

#print axioms localRecent
#print axioms hostRecent
#print axioms updated
end Makoto.S1.Raw.EchoBudget.Guards.SendLoop
