import HostTaskReplyPending

/-! Leave the failed arm and then the completed body of the main
    loop. These two pops and the header transition leave the
    ordinary memory, task frame and tick count unchanged. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured.Reply
open Schema Raw.Full Mutex.Accept
open Mutex (Start)
open Constructor.Entry.Dispatch.Rules.Levels
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b worker : Raw.Budget} {q u c v : Start}
    {body : Raw.Block} {l : Raw.Loop} {outer : Raw.Window} {i n k : Nat}
    {j : Post.Task} {ops : List EchoShared.Op} {op : EchoShared.Op}
    {xs : List Nat} {level minimum slice : Nat}

namespace Refusal
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Raw.Full.Goal
variable {f g : Func} {x : Int} {a : Mem} {m : Marks} {s : Store} {t : Host.State}
variable {y : Int} {d : Again.Increment} {lim : Raw.Budget}

theorem pop (done : body[i]? = none) (typed : Calls.shape p a.host.calls = true)
    (free : vacant a = true) (rest : Raw.Spine Raw.Window) (aux : S1.Frame)
    (xs : List Nat) (f : Func) (n : Nat) (b : Raw.Budget) :
    runPathAt b p f (0 :: xs) ⟨window body i rest n,a,aux⟩ =
      runPathAt b p f xs ⟨atStack rest n,a,aux⟩ := by
  have fetch : Raw.machine.fetch ⟨body,i⟩ = none := by simp [Raw.machine,Raw.advance,done]
  have shape : (Mutex.generic HostReserve.VC.Package.Echo.Parent.grant).shape p f a = true :=
    typed
  rw [runPathAt]
  simp only [window,atStack,Raw.Full.place,Mutex.independent,spent,effectAt,Raw.step,
    Raw.dispatch,fetch,shape,free,beq_self_eq_true]
  rfl

theorem loop (site : l.site = 32) (typed : Calls.shape p a.host.calls = true)
    (free : vacant a = true) (outer : Raw.Window) (aux : S1.Frame)
    (f : Func) (n : Nat) (b : Raw.Budget) :
    runPathAt b p f [32] ⟨atStack [.loop l .body false,.block outer] n,a,aux⟩ =
      some ⟨top l outer n,a,aux⟩ := by
  have shape : (Mutex.generic HostReserve.VC.Package.Echo.Parent.grant).shape p f a = true :=
    typed
  rw [runPathAt]
  simp only [atStack,Raw.Full.place,site,Mutex.independent,spent,effectAt,shape,free,
    beq_self_eq_true]
  rfl

theorem tail (shape : Tail body l outer m) (typed : Calls.shape p a.host.calls = true)
    (free : vacant a = true) (aux : S1.Frame) (f : Func) (n : Nat) (b : Raw.Budget) :
    runPathAt b p f [0,0,32] ⟨during body l outer m 4 n,a,aux⟩ =
      some ⟨top l outer n,a,aux⟩ := by
  refine (pop (body := failure m) (i := 4) rfl typed free
    (cursor body l outer 17 n).live.stack aux [0,32] f n b).trans ?_
  refine (pop shape.done typed free [.loop l .body false,.block outer] aux [32] f n b).trans ?_
  exact loop shape.loop typed free outer aux f n b

#print axioms pop
#print axioms loop
#print axioms tail
end Refusal
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured.Reply
