import HostParentShutdown

/-! Reflect the complete parent ledger. The two auxiliary handles
    have to coexist with holes in the ordinary local slots. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
open Mutex.Accept
open HostReserve.VC.Package.Echo.Parent (emptyObs)
namespace Parent

variable {p : Schema.Program} {f : Func} {body : Raw.Block} {l : Raw.Loop}
    {fd : Int} {cap n : Nat} {v w : Mutex.Start} {c : Raw.Config Raw.Window}
    {s : Store} {worker : Raw.Budget} {m : Mutex.Machine}

open Mutex.Accept.Continuous
open Shutdown Shutdown.Joint
open Shutdown.Joint.Passage.Frontier.ListenerSteps
variable {j u : Signal.Joint} {z : Shutdown.Spans} {k : Nat}
    {level minimum slice : Nat} {caller : Raw.Budget} {o : Heap.Oracle}
    {service : HostBox.Request emptyObs} {xs : List Nat}

def held (x y : Option Makoto.S1.Value) : Bool :=
  match x,y with
  | some (.shared (.mutex 1)),some (.shared (.atomic 2)) => true
  | _,_ => false

theorem handles {x y : Option Makoto.S1.Value} :
    held x y = true ↔ x = some (.shared (.mutex 1)) ∧ y = some (.shared (.atomic 2)) := by
  constructor
  · unfold held
    split <;> simp_all
  · rintro ⟨rfl,rfl⟩
    rfl

def checked (p : Schema.Program) (v : Mutex.Start) (fd : Int) (cap n : Nat) : Bool :=
  let x := v.data.host.calls
  let ys := (store v).locals
  decide (0 < cap ∧ cap ≤ n ∧ n < 2^64) &&
  p.fns[10]?.isSome && decide (x.live.fid = 10) && x.saved.isEmpty &&
  x.live.back.isEmpty && x.live.views.isEmpty && Calls.shape p x &&
  (Calls.engine.owned x).isEmpty && decide (Calls.engine.books x = (store v).retired) &&
  (store v).tickets.isEmpty &&
  decide (ys[3]? = some (number cap .U64)) && decide (ys[5]? = some (number fd .I64)) &&
  decide (ys[12]? = some Raw.Full.empty) && decide (ys[17]? = some Raw.Full.empty) &&
  held (v.aux 12) (v.aux 17) &&
  decide (ys[21]? = some (number (waiter cap) .U64)) &&
  decide (ys[22]? = some (number n .U64))

theorem reflects : checked p v fd cap n = true ↔ Account p v fd cap n := by
  simp only [checked,Bool.and_eq_true,decide_eq_true_eq,Option.isSome_iff_exists,
    List.isEmpty_iff,handles,and_assoc]
  constructor
  · rintro ⟨pos,lo,hi,⟨f,fn⟩,live,saved,back,views,shape,own,book,tickets,
      limit,listener,l,r,mu,atom,parent,last⟩
    exact ⟨⟨pos,lo,hi⟩,⟨f,fn,live,saved,back,views,shape,own,book,tickets,
      ⟨limit,listener⟩,l,r⟩,⟨mu,atom⟩,parent,last⟩
  · rintro ⟨⟨pos,lo,hi⟩,⟨f,fn,live,saved,back,views,shape,own,book,tickets,
      ⟨limit,listener⟩,l,r⟩,⟨mu,atom⟩,parent,last⟩
    exact ⟨pos,lo,hi,⟨f,fn⟩,live,saved,back,views,shape,own,book,tickets,
      limit,listener,l,r,mu,atom,parent,last⟩

#print axioms handles
#print axioms reflects
end Parent
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
