import HostMixedCapacityLoop

/-! Prove both initial approaches directly. The zero limit path
    uses six ticks through the loop statement. A nonzero limit uses
    seven, including the scheduler query at site 28. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs grant)
open Mutex.Accept
open Listener.Positive (steps identify)
open EchoParent (SetupSpans noWake wake testZero currentOp)
open EchoReceive (numberLive bitLive numberFree bitFree putOther)
variable {p : Schema.Program} {f g : Schema.Func}
    {req service : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Plan} {addr : Int} {cap : Nat} {y : Trial emptyObs} {j : Constructor.Request}
    {minimum slice level n k : Nat} {worker b u : Raw.Budget} {o : Heap.Oracle}
    {a v w : Mutex.Start} {t : Mutex.Table} {z : SetupSpans}
    {body : Raw.Block} {s s' : Store} {c c' : Raw.Config Raw.Window}

variable {fd : Int} {l : Raw.Loop} {xs : List Nat}

theorem zero (base : Frame p f a) (live : Local p f (store a) fd 0)
    (source : Layout p f body z) (atTest : a.ctrl = OptionStep.frame body 17 n)
    (loop : Raw.Retry.listener body = some l) (paid : n+6 ≤ b.steps) :
    steps b p f (25::26::27::0::30::31::32::xs) a =
      steps b p f xs (headerAt a body l n 0) := by
  refine (test base live source atTest (by omega : n+2 ≤ b.steps)).trans ?_
  refine (noTask base live source (by omega : n+3 ≤ b.steps)).trans ?_
  exact loopEntry base live source loop paid

theorem positive (base : Frame p f a) (live : Local p f (store a) fd cap)
    (source : Layout p f body z) (atTest : a.ctrl = OptionStep.frame body 17 n)
    (loop : Raw.Retry.listener body = some l)
    (bounded : cap ≠ 0) (bound : cap ≤ EchoCounter.ceiling)
    (free : (store a).locals[20]? = some empty) (level : Nat) :
    Listener.Positive.setup p level a = some (headerAt a body l n cap) := by
  let b := Listener.Positive.clock level a
  let v := chosen a body z n cap
  let u := afterCall a body z (n+2) (compared (store a) cap)
  let w := headerAt a body l n cap
  have ticks : b.steps = n+7 := by simp [b,Listener.Positive.clock,atTest,OptionStep.frame]
  have entry : p.entry = some 10 := by
    have opts := Both.options source.counter
    simp only [acceptsOption,Bool.and_eq_true,beq_iff_eq] at opts
    exact opts.1.1.2
  have valid : Listener.Positive.active a = true := by
    simp [Listener.Positive.active,atTest,OptionStep.frame,base.caller.active,base.caller.views,
      base.saved,base.back,vacant,show a.data.host.calls.live.store.locals[12]? = some empty
        from live.mutex, show a.data.host.calls.live.store.locals[17]? = some empty from live.counter]
  have lo : 0 < (cap : Int) := by omega
  have hi : (cap : Int) < 2^64 := by unfold EchoCounter.ceiling at bound; omega
  have lim : Listener.Positive.limit a = some (cap : Int) := by
    simp only [Listener.Positive.limit,live.limit,number,lo,hi]
    rfl
  have first : steps b p f [25,26] a = some v :=
    test (xs := []) base live source atTest (by omega)
  have call : identify p b v = some u :=
    (task base live source bounded free (by omega : n+3 ≤ b.steps)).1
  have clock : n+cost cap+3 = b.steps := by simp [cost,bounded,ticks]
  have last : steps b p f [29,0,30,31,32] u = some w :=
    (useTask (xs := [30,31,32]) base live source bounded (by omega : n+4 ≤ b.steps)).trans
      (loopEntry (xs := []) base live source loop (Nat.le_of_eq clock))
  have live' : Listener.Positive.active w = true := base.active (typedSeed live source).2 _ _
  have site : l.site = 32 := by
    unfold Raw.Retry.listener at loop
    split at loop <;> cases loop
    rfl
  have header : Listener.Positive.header w = true := by
    simp [Listener.Positive.header,w,headerAt,top,Mutex.movedTo,site]
  have shape : Listener.Positive.installed w cap = true := by
    obtain ⟨poll,flag,slot,id⟩ := seededOK live source
    change EchoParent.Poll (store w) fd cap (waiter cap) 0 at poll
    change (store w).locals[18]? = _ at flag
    change (store w).locals[19]? = _ at slot
    change (store w).locals[20]? = _ at id
    have tag := poll.parent
    simp only [waiter,bounded,decide_false,if_false] at flag slot id tag
    simp [Listener.Positive.installed,live',header,poll.limit,flag,slot,id,tag,poll.count]
  have endTime : w.ctrl.ticks = b.steps := clock
  change Listener.Positive.setup p level a = some w
  simp only [Listener.Positive.setup,entry,valid,source.fn,lim,show Listener.Positive.clock level a = b
    from rfl,first,call,last,shape,endTime,beq_self_eq_true,Bool.and_self,guard,ite_true,
    Option.bind_eq_bind,Option.bind_some,Option.pure_def]

theorem reached (h : Context p req r x q addr cap) (ok : ready p = true)
    (listener : 0 ≤ descriptor x addr) (filled : Filled p r x y)
    (mk : make p req.budget (node req r x q addr y) = some j) (level : Nat) :
    let a := parentAt (node req r x q addr y) j (code r x q)
    ∃ l, Raw.Retry.listener (code r x q) = some l ∧
      let u := headerAt a (code r x q) l a.ctrl.ticks cap
      EchoParent.Poll (store u) (descriptor x addr) cap (waiter cap) 0 ∧
      Listener.Positive.Kept a u ∧
      if cap = 0 then
        steps ⟨a.ctrl.ticks+6,level⟩ p r.parent [25,26,27,0,30,31,32] a = some u
      else
        Listener.Positive.setup p level a = some u ∧ Listener.Positive.Entry p level a u := by
  intro a
  obtain ⟨z,l,source,loop⟩ := inspected h ok
  obtain ⟨base,live,free⟩ := start h source listener filled mk
  have atTest : a.ctrl = OptionStep.frame (code r x q) 17 a.ctrl.ticks := rfl
  refine ⟨l,loop,(seededOK live source).1,⟨rfl,rfl,rfl,rfl,rfl⟩,?_⟩
  split
  next off =>
    subst cap
    exact zero (xs := []) base live source atTest loop (Nat.le_refl _)
  next on =>
    have hit := positive base live source atTest loop on h.frame.bound free level
    exact ⟨hit,Listener.Positive.checked hit⟩

#print axioms zero
#print axioms positive
#print axioms reached
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
