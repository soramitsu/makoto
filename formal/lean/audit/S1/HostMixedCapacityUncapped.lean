import HostMixedCapacityRoutes
import HostTaskVariableLift

/-! The uncapped path spends seven discovery positions,
    including a free block pop. It reaches the same initial
    loop header as the capped path with the no-wake value. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs grant)
open Mutex.Accept
open Listener.Configured (install eligible openAt receive send)
open EchoParent (SetupSpans testZero)
variable {p : Schema.Program} {f : Schema.Func}
    {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Plan} {addr : Int} {cap : Nat} {y : Trial emptyObs} {j : Constructor.Request}
    {minimum slice level n : Nat} {worker b : Raw.Budget} {o : Heap.Oracle}
    {a u : Mutex.Start} {t : Mutex.Table} {z : SetupSpans} {m : Mutex.Machine}
    {body : Raw.Block} {fd : Int} {l : Raw.Loop}

open Listener.Configured.Discovery (Lead stop one ordinary silentStep)

def sites : List Nat := [25,26,27,0,30,31,32]

theorem prefixAt (base : Frame p f a) (live : Local p f (store a) fd 0)
    (source : Layout p f body z) (atTest : a.ctrl = OptionStep.frame body 17 n)
    (loop : Raw.Retry.listener body = some l) (paid : n+6 ≤ b.steps) :
    Lead p b f sites a (headerAt a body l n 0) := by
  let w := Mutex.movedTo a (OptionStep.frame body 21 (n+cost 0+2)) (seeded (store a) 0)
  have first : Listener.Positive.steps b p f [25,26,27,0,30,31] a = some w := by
    refine (test base live source atTest (by omega : n+2 ≤ b.steps)).trans ?_
    refine (noTask base live source (by omega : n+3 ≤ b.steps)).trans ?_
    exact seed (xs := []) base live source (by change n+5 ≤ b.steps;omega)
  have last : Listener.Positive.steps b p f [32] w = some (headerAt a body l n 0) :=
    enter (xs := []) base (typedSeed live source).2 loop (n := n+5) paid
  have go : stop w = false := by
    unfold Raw.Retry.listener at loop
    split at loop <;> try contradiction
    rename_i block limit loc seen
    have fetch : Raw.machine.fetch ⟨body,21⟩ =
        some (⟨.While [] (.Const (.Bool true)) [] [] block limit,32,loc⟩,⟨body,22⟩) := by
      simp [Raw.machine,Raw.advance,seen]
    simp only [stop,Listener.header,sharedCopy,w,Mutex.movedTo,OptionStep.frame,fetch]
    rfl
  obtain ⟨_,silent,v,step,after⟩ := silentStep last
  cases after
  exact (Listener.Configured.Discovery.ordinary first (by decide) go).append
    (Listener.Configured.Discovery.one step silent rfl)

theorem uncapped {v : Mutex.Start} {flag : Bool} {status : Int}
    (h : Context p req r x q addr 0) (ok : ready p = true)
    (listener : 0 ≤ descriptor x addr) (filled : Filled p r x y)
    (mk : make p req.budget (node req r x q addr y) = some j)
    (loop : Raw.Retry.listener (code r x q) = some l) :
    let a := parentAt (node req r x q addr y) j (code r x q)
    let u := headerAt a (code r x q) l a.ctrl.ticks 0
    (Listener.Configured.discover p b r.parent 41 u).isSome = true →
    Listener.Configured.receive p b u = some (flag,v,status) →
    Listener.Configured.receive p b a = some (flag,v,status) := by
  intro a u short hit
  obtain ⟨z,source⟩ := layout h (Bool.and_eq_true_iff.mp ok).1
  obtain ⟨base,live,_⟩ := start h source listener filled mk
  have site : a.ctrl = OptionStep.frame (code r x q) 17 a.ctrl.ticks := rfl
  have paid : a.ctrl.ticks+6 ≤ b.steps :=
    Nat.le_trans (Nat.le_of_lt (Listener.Configured.received hit).time.1)
      (Listener.Configured.received hit).time.2
  have first := prefixAt base live source site loop paid
  exact first.forward source.fn (atDecision base live source site).reader
    (Nat.le_add_right _ 6) rfl (by decide : sites.length + 41 ≤ 48) short hit

#print axioms prefixAt
#print axioms uncapped
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
