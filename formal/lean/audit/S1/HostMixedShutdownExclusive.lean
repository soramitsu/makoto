import HostMixedShutdownReached

/-! A successful listener shutdown excludes a simultaneous accept.
    The observed event sequence follows the same silent prefix for
    both operations. Its first host request must be the close. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity
open Mutex.Accept
open Listener.Configured (time)
variable {p : Schema.Program} {f : Schema.Func}
    {minimum slice level : Nat} {b : Raw.Budget}
    {u v w : Mutex.Start} {fd : Int}

namespace Polling

namespace Shutdown.Close
open Listener.Positive (steps close readyClose)
open Listener.Configured.Discovery (silentStep witness)
open Relay.Entry.Suffix (asked seen)
open Worker.Joint.Listener (net)
variable {limit : Listener.Positive.Limit} {xs ys : List Nat}
    {site : HostLive.Site} {reply : Host.Reply}

theorem observed (fn : p.fns[10]? = some f) (ok : readyClose p f v limit = true)
    (signed : Raw.Data.inRange .I64 limit.fd = true) :
    asked p v = [(net limit.fd,(v.data.host.tape 0 (net limit.fd)).val)] := by
  have issued := Listener.Positive.issuing fn signed ok
  obtain ⟨win,tail,loc,next,stack,fetch⟩ := issued.locate
  have base := fixedFrame fn issued.active
  have prep := issued.call
  unfold store at prep
  have active : v.data.host.calls.live.fid = 10 := base.caller.active
  have views : v.data.host.calls.live.views = [] := base.caller.views
  have call : Machine.check p v.data.host.calls Worker.Joint.Listener.close =
      some (f,net limit.fd) := by
    simp [Machine.check,active,fn,prep,Machine.writable,views,guard]
  simp only [readyClose,Bool.and_eq_true] at ok
  have mark := ok.1.1.2
  simp only [asked,Constructor.Entry.Transcript.ask,stack,fetch,Option.bind_eq_bind,
    Option.bind_some,mark,ite_true,call]
  rfl

theorem nextRequest (walk : steps b p f xs v = some u)
    (ran : runPathAt b p f [65] u = some w)
    (issued : asked p u = [(net fd,(u.data.host.tape 0 (net fd)).val)])
    (log : seen b p f ys v = [(site,reply)]) :
    site = net fd := by
  induction xs generalizing v ys with
  | nil =>
    cases walk
    cases ys with
    | nil => contradiction
    | cons i ys =>
      have first := (Listener.Configured.Discovery.head ran).2.2 ys
      have same : seen b p f (i::ys) u = seen b p f (65::ys) u := by rw [seen,seen]
      rw [same,first,issued,List.cons_append,List.cons.injEq,Prod.mk.injEq] at log
      exact log.1.1.symm
  | cons i xs ih =>
    obtain ⟨_,off,q,hit,rest⟩ := silentStep walk
    cases ys with
    | nil => contradiction
    | cons j ys =>
      have same : seen b p f (j::ys) v = seen b p f (i::ys) v := by rw [seen,seen]
      rw [same,(Listener.Configured.Discovery.head hit).2.2 ys,off,List.nil_append] at log
      exact ih rest log

theorem exclusive (ok : close p b v = some w) : Listener.Configured.receive p b v = none := by
  simp only [close,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨_,_,a,met,f,fn,r,walk,_,⟨ready,_⟩,u,step,_⟩ := ok
  have event := observed fn ready (Listener.Positive.met met).socket.2
  cases read : Listener.Configured.receive p b v with
  | none => rfl
  | some result =>
    obtain ⟨flag,q,x⟩ := result
    obtain ⟨g,ys,slot,_,_,site,reply,log,op,_⟩ := (witness.mp read).steps
    cases Option.some.inj (slot.symm.trans fn)
    rw [nextRequest walk step event log] at op
    contradiction

theorem noAccept (ok : close p (time level minimum slice v) v = some w) :
    Response.attempt p level minimum slice v = none := exclusive ok

#print axioms observed
#print axioms nextRequest
#print axioms exclusive
#print axioms noAccept
end Shutdown.Close
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
