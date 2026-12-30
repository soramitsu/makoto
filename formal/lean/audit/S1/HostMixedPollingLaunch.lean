import HostMixedPollingRead

/-! Eliminate read fallback at every reachable retry. An
    arbitrary tape leaves a duty only on reaching a socket. -/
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

namespace Polling
open Listener.Configured.Discovery (Lead stop one ordinary silentStep)
open Listener.Positive (steps)
variable {s : Store} {before after : Raw.Config Raw.Window} {i k : Nat}
    {ad : Raw.Advice} {tail : Raw.Spine Raw.Window} {first : Bool} {xs : List Nat}
open EchoParent (Spans onCode offCode doneCode retryCode acceptOp negative)
open EchoReceive (putOther bitLive bitFree numberLive numberFree)
variable {mark : Spans}
variable {arm1 arm2 inner : Raw.Block} {loc : Schema.Span} {value : Bool} {jSlot : Nat}


variable {hi lo : Schema.Span}
open Listener.Configured.Discovery (Path head)
open Relay.Entry.Suffix (seen)

variable {d : Mutex.Machine} {service : HostBox.Request emptyObs}

def Launches (p : Schema.Program) (f : Func) (body : Raw.Block) (l : Raw.Loop)
    (fd : Int) (cap level minimum slice : Nat) (worker : Raw.Budget)
    (m d : Mutex.Machine) (t : Mutex.Table) (a : Mutex.Start) : Prop :=
  ∀ n s v, Response.Retry p level minimum slice t a n s v →
    ∀ w, Response.attempt p level minimum slice v = some (false,w,answer v fd) →
      Arrived p f body l fd cap w (answer v fd) →
        Response.branches p level minimum slice worker m d (s.resume 1 10 w) w

theorem launches (root : Valid p f body l fd cap level minimum slice a)
    (loop : Raw.Retry.listener body = some l) (src : Script p f l mark)
    (ops : Tail f l hi lo) (wide : 14 ≤ slice) :
    Response.Ends p level minimum slice worker m d t a ↔
      Launches p f body l fd cap level minimum slice worker m d t a := by
  constructor
  · intro ends n s v chain w hit _
    exact (ends n s v chain).2 w _ hit
  intro done n s v chain
  obtain ⟨flag,w,read,valid⟩ := readable root loop src ops wide chain
  constructor
  · intro none
    rw [none] at read
    contradiction
  intro u status hit
  rw [hit] at read
  cases read
  exact done n s v chain _ hit valid

def required (p : Schema.Program) (f : Func) (req service : HostBox.Request emptyObs)
    (level minimum slice : Nat) (worker : Raw.Budget) (m : Mutex.Machine)
    (v : Mutex.Start) (j : Constructor.Request) (body : Raw.Block) (fd : Int) (cap : Nat) : Prop :=
  let d := Response.control p level minimum slice worker req.budget req.oracle m
  let t := launch v j body
  let a := parentAt v j body
  Both.allows req service v.ctrl.ticks 1 0 = true →
    Both.allows req service v.ctrl.ticks 6 1 = true →
      match Raw.Retry.listener body with
      | none => False
      | some l =>
        let goal := Launches p f body l fd cap level minimum slice worker m d
        let u := headerAt a body l a.ctrl.ticks cap
        if cap = 0 then goal t a else goal (t.resume 1 10 u) u

theorem reduces (h : Context p req r x q addr cap) (ok : ready p = true)
    (checks : check p = true) (extra : suffix p = true)
    (listener : 0 ≤ descriptor x addr) (filled : Filled p r x y)
    (mk : make p req.budget (node req r x q addr y) = some j)
    (wide : 19 ≤ slice) :
    let v := node req r x q addr y
    Response.required p req service level minimum slice worker m v j (code r x q) cap ↔
      required p r.parent req service level minimum slice worker m v j (code r x q)
        (descriptor x addr) cap := by
  intro v
  obtain ⟨z,l,source,loop⟩ := inspected h ok
  obtain ⟨mark,src⟩ := script source loop checks
  obtain ⟨hi,lo,ops⟩ := tailOf source loop extra
  have enough : 14 ≤ slice := by omega
  unfold Response.required required
  rw [loop]
  refine forall_congr' fun _ => forall_congr' fun _ => ?_
  by_cases off : cap = 0
  · subst cap
    simp only [if_true]
    exact launches (uncappedRead h ok listener filled mk loop src ops wide) loop src ops enough
  simp only [if_neg off]
  obtain ⟨base,live,_⟩ := Capacity.start h source listener filled mk
  let a := parentAt v j (code r x q)
  let u := headerAt a (code r x q) l a.ctrl.ticks cap
  have here : InLoop p r.parent (code r x q) l (descriptor x addr) cap u :=
    ⟨a,_,_,true,base,Empty.initial live source,rfl⟩
  exact launches (here.read loop src ops enough) loop src ops enough

#print axioms launches
#print axioms reduces
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
