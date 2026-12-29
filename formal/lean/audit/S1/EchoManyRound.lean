import EchoManyAccount

/-! A complete worker segment. The host state produced by accept goes into
    its first receive. The host state after close is the next caller's state.
    The dispatcher is specialized to the current worker stream. -/
namespace Makoto.S1.HostLive.StaticFlow.Worker.Joint.Many
open Schema Raw Full Goal Capture Tasks Tasks.Rights
open Single (cells worker parent sender fuel)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {obs : Machine.Obs}

def finishAtSocket (f : Func) (d : Turn.Code) (up : Store) (listener fd : Int) (w : IOState obs) : Tail :=
  let code := EchoParent.status (Machine.tail w.tape) (Listener.net listener)
  ⟨f,Listener.saved up code,d.atomic,(w.tape 0 (EchoClose.net fd)).val.status,code⟩

def Round (p : Schema.Program) (f : Func) (sp : EchoParent.Spans) (d : Turn.Code)
    (listener : Int) (cap : Nat) (base : Meaning) (input : Calls.Oracle)
    (n : Nat) (fd : Int) (z endState : State obs) : Prop :=
  let w := afterAccept listener z.io
  let m := worker fd input
  let r := z.source fd
  ∃ up es last t u v,
    Accepted p f (parent z.caller input) sp z.caller up listener fd cap n z.io ∧
    Ready r n (rx z.reports) (tx z.reports) (start cells fd 1) ∧
    EchoParent.FirstRead p d.fn d.body d.span cells fd 1 (cells.worker fd 1)
      m w.world w.tape ⟨11,2⟩ ∧
    Stream p d m fd 1 base (sender d) (fuel d) z.next 0 (EchoStart.initialized fd 1)
      w initial 0 es last t ∧
    Turn.Finish p d m fd 1 last t ∧ Returns p d cells last fd n t ∧
    Ordered p es ∧ es.all (agrees p d.stmt cells.mutexId cells.counterId cells.counterTag z.next) = true ∧
    Result (ctx p d es) r fd 1 (rx z.reports) (tx z.reports) u ∧
    Reachable (service (ctx p d es) (finishAtSocket f d up listener fd t))
      (.running r) (.running v) ∧
    EchoDetach.run p (back cells fd 1 z.next).snapshot = some (some z.next,cells.parent fd 1) ∧
    v.tasks.read z.next = some (.done 14 Full.unit) ∧
    (∀ k ticket, Holds owns v k ticket → ticket.key ≠ .worker z.next) ∧
    Keeps r v ∧ endState = post z fd v up t es

variable {p : Schema.Program} {f : Func} {sp : EchoParent.Spans} {d : Turn.Code}
    {fa : EchoParent.FailureSpans} {setup : EchoParent.SetupSpans}
    {listener fd : Int} {cap n : Nat} {base : Meaning} {input : Calls.Oracle}
    {z out : State obs}

theorem one (entry : EchoParent.Site p f fa setup sp) (site : Turn.Site p d)
    (ok : EchoDetach.check p = true) (bound : cap ≤ EchoCounter.ceiling)
    (socket : Descriptor fd) (room : n < cap) (account : Account listener cap n z)
    (base : Meaning) (input : Calls.Oracle) :
    ∃ out, Round p f sp d listener cap base input n fd z out ∧
      Account listener cap (n+1) out ∧ out.sockets = z.sockets ++ [fd] ∧
      EchoTransfer.endSlots (cells.parent out.prior 1).slots =
        some (setSlot (setSlot (cells.parent out.prior 1).slots 17 none) 12 none) := by
  have who : EchoParent.Caller p f (parent z.caller input) := ⟨entry.fn,rfl,rfl⟩
  obtain ⟨up,accepted⟩ := acceptOne entry who account.wait room bound socket z.io
  have copy := accepted
  obtain ⟨_,_,_,_,_,_,_,_,_,_,wait,fork⟩ := copy
  have ready := account.ready.rearm fd
  obtain ⟨read,es,last,t,u,stream,done,order,seen,run⟩ :=
    Joint.fromFork (m := worker fd input) (b := sender d) (fuel := fuel d)
      fork site rfl rfl (Nat.zero_lt_succ 0) ⟨11,2⟩ (by decide) (by decide)
      (Nat.zero_lt_succ 0) (Nat.le_refl _) (Nat.le_refl _) base (afterAccept listener z.io)
      blocked ready.good ready.valid ready.live ready.stats ready.order
  let a := finishAtSocket f d up listener fd t
  have result : Result (ctx p d es) (z.source fd) fd 1 (rx z.reports) (tx z.reports) u := run
  obtain ⟨v,trace,valid,detach,finished,unused,kept⟩ :=
    advance ready fork ok order result a (site.exit.close.recognized .service)
      (countStep (Nat.lt_of_lt_of_le room bound))
  refine ⟨post z fd v up t es,⟨up,es,last,t,u,v,accepted,ready,read,stream,done,
    returns site done account.wait.poll.bound cells,order,seen,run,trace,detach,finished,unused,kept,rfl⟩,
    nextAccount account wait valid finished kept,?_,EchoTransfer.cleanup fork.ready⟩
  simp [State.sockets,post]

/-- Each accept boundary supplies a new admitted response to the parent.
    The pool and the rest of the worker tape are threaded through every round. -/
inductive Chain (p : Schema.Program) (f : Func) (sp : EchoParent.Spans) (d : Turn.Code)
    (listener : Int) (cap : Nat) (base : Meaning) (input : Calls.Oracle) :
    Nat → List Int → State obs → State obs → Prop where
  | last {n : Nat} {fd : Int} {z out : State obs} (step : Round p f sp d listener cap base input n fd z out)
      (account : Account listener cap (n+1) out) :
      Chain p f sp d listener cap base input n [fd] z out
  | cons {n : Nat} {fd : Int} {rest : List Int} {z mid last : State obs}
      (step : Round p f sp d listener cap base input n fd z mid)
      (account : Account listener cap (n+1) mid)
      (tail : Chain p f sp d listener cap base input (n+1) rest mid last) :
      Chain p f sp d listener cap base input n (fd::rest) z last

theorem many (entry : EchoParent.Site p f fa setup sp) (site : Turn.Site p d)
    (ok : EchoDetach.check p = true) (bound : cap ≤ EchoCounter.ceiling)
    (base : Meaning) (input : Calls.Oracle) {fds : List Int} (nonempty : fds ≠ [])
    (valid : ∀ fd ∈ fds, Descriptor fd) (count : n + fds.length = cap)
    (account : Account listener cap n z) :
    ∃ out, Chain p f sp d listener cap base input n fds z out ∧
      Account listener cap cap out ∧ out.sockets = z.sockets ++ fds ∧
      EchoTransfer.endSlots (cells.parent out.prior 1).slots =
        some (setSlot (setSlot (cells.parent out.prior 1).slots 17 none) 12 none) := by
  induction fds generalizing n z with
  | nil => contradiction
  | cons fd rest ih =>
    simp only [List.length_cons] at count
    obtain ⟨mid,step,h,next,cleanup⟩ :=
      one entry site ok bound (valid fd (by simp)) (by omega) account base input
    by_cases empty : rest = []
    · subst rest
      have eq : n + 1 = cap := by simpa using count
      exact ⟨mid,.last step h,by simpa only [eq] using h,next,cleanup⟩
    · obtain ⟨endState,tail,final,all,done⟩ :=
        ih empty (fun i mem => valid i (.tail _ mem)) (by omega) h
      exact ⟨endState,.cons step h tail,final,by simp [all,next],done⟩

#print axioms one
#print axioms many
end Makoto.S1.HostLive.StaticFlow.Worker.Joint.Many
