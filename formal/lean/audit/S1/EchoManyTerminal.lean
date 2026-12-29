import EchoManyRound

/-! Close after exactly the requested number of granted spawns. Each worker
    is scheduled to completion before the next accept. The projected parent
    is rearmed only at a successful accept, with fresh admitted accept input.
    This is a sequence of dispatchers, not a claim about every schedule. -/
namespace Makoto.S1.HostLive.StaticFlow.Worker.Joint.Many
open Schema Raw Full Goal Capture Tasks Tasks.Rights
open Single (cells worker parent sender fuel)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {obs : Machine.Obs} {p : Schema.Program} {f : Func} {sp : EchoParent.Spans} {d : Turn.Code}
    {fa : EchoParent.FailureSpans} {setup : EchoParent.SetupSpans}
    {listener : Int} {cap n : Nat} {base : Meaning} {input : Calls.Oracle}
    {z out : State obs} {fds : List Int}

theorem Chain.latest (run : Chain p f sp d listener cap base input n fds z out) :
    ∃ k fd prev, Round p f sp d listener cap base input k fd prev out := by
  induction run with
  | last step _ => exact ⟨_,_,_,step⟩
  | cons _ _ _ ih => exact ih

def Exits (p : Schema.Program) (f : Func) (sp : EchoParent.Spans) (d : Turn.Code)
    (listener : Int) (cap : Nat) (input : Calls.Oracle) (out : State obs) : Prop :=
  let code := EchoParent.status out.io.tape (Listener.net listener)
  let saved := Listener.saved out.caller code
  Listener.Checked p f (parent out.caller input) out.caller listener cap sp
    out.io.world out.io.tape saved ∧
  EchoTransfer.endSlots (cells.parent out.prior 1).slots =
    some (setSlot (setSlot (cells.parent out.prior 1).slots 17 none) 12 none) ∧
  ∃ before es t,
    out.history.getLast? = some ⟨(before : Joint.Pool).tasks.next,out.prior,es⟩ ∧
    out.io = afterClose t ∧
    let driver := service (ctx p d es) (finishAtSocket f d out.caller listener out.prior t)
    Reachable driver (.running before) (.running out.pool) ∧
    Reachable driver (.running out.pool) (.exit (number 0 .U8)) ∧
    Reachable driver (.running before) (.exit (number 0 .U8))

theorem shutdown (entry : EchoParent.Site p f fa setup sp) (site : Turn.Site p d)
    (suffix : Listener.accepts p f = true) (pos : cap ≠ 0)
    (run : Chain p f sp d listener cap base input n fds z out)
    (final : Account listener cap cap out)
    (cleanup : EchoTransfer.endSlots (cells.parent out.prior 1).slots =
      some (setSlot (setSlot (cells.parent out.prior 1).slots 17 none) 12 none)) :
    Exits p f sp d listener cap input out := by
  have who : EchoParent.Caller p f (parent out.caller input) := ⟨entry.fn,rfl,rfl⟩
  have close := Listener.shutdown who suffix final.wait.poll (by omega) final.wait.late sp
    out.io.world out.io.tape
  refine ⟨close,cleanup,?_⟩
  obtain ⟨k,fd,prev,step⟩ := run.latest
  obtain ⟨up,es,last,t,u,v,_,_,_,_,_,_,_,_,_,trace,_,_,_,_,eq⟩ := step
  subst out
  let a := finishAtSocket f d up listener fd t
  have lastRun := Joint.stop (ctx p d es) a (site.exit.close.recognized .poll)
    close.2.2.2.2.2.1 final.ready.live final.ready.counter
  have join : ∀ x, Reachable (service (ctx p d es) a) (.running v) x →
      Reachable (service (ctx p d es) a) (.running (prev.source fd)) x := by
    intro x walk
    induction walk with
    | refl => exact trace
    | step _ next ih => exact .step ih next
  exact ⟨prev.source fd,es,t,by simp [post,State.next,State.source,rearm,Tasks.Pool.resume,Table.put],
    rfl,trace,lastRun,join _ lastRun⟩

def Completes (p : Schema.Program) (f : Func) (sp : EchoParent.Spans) (d : Turn.Code)
    (listener : Int) (fds : List Int) (base : Meaning) (input : Calls.Oracle) (w : IOState obs) : Prop :=
  let cap := fds.length
  let initial := beginAt listener cap w
  Account listener cap 0 initial ∧
  ∃ out, Chain p f sp d listener cap base input 0 fds initial out ∧
    Account listener cap cap out ∧ out.sockets = fds ∧
    (∀ i x, Holds owns out.pool i x → i = mainId ∧ (x = cells.mu.ticket ∨ x = cells.atom.ticket)) ∧
    Exits p f sp d listener cap input out

theorem completes (release : EchoProgram.Release p) (entry : EchoParent.Site p f fa setup sp)
    (site : Turn.Site p d) (suffix : Listener.accepts p f = true)
    (pos : 0 ≤ listener) (typed : Data.inRange .I64 listener = true)
    (nonempty : fds ≠ []) (bound : fds.length ≤ EchoCounter.ceiling)
    (valid : ∀ fd ∈ fds, Descriptor fd)
    (base : Meaning) (input : Calls.Oracle) (w : IOState obs) :
    Completes p f sp d listener fds base input w := by
  have transfer : EchoTransfer.check p = true :=
    (Bool.and_eq_true_iff.mp release.program.parent).2
  have detach : EchoDetach.check p = true := (Bool.and_eq_true_iff.mp transfer).2
  have initial := first pos typed fds.length w
  obtain ⟨out,chain,account,all,cleanup⟩ :=
    many entry site detach bound base input nonempty valid (Nat.zero_add _) initial
  exact ⟨initial,out,chain,account,all,fun _ _ held => account.noTickets held,
    shutdown entry site suffix (by simpa using nonempty) chain account cleanup⟩

theorem certified {bs : List UInt8} (ok : Single.complete bs = true) :
    ∃ p f fa setup sp d, (∀ q, Represents bs q ↔ q = p) ∧ EchoProgram.Release p ∧
      EchoParent.Site p f fa setup sp ∧ f.locals.length = 50 ∧ Turn.Site p d ∧
      (∃ m, Follows p m) ∧
      ∀ m, Follows p m → @EchoProgram.AllQuestions p m ∧
        ∀ (listener : Int) (fds : List Int), 0 ≤ listener → Data.inRange .I64 listener = true →
          fds ≠ [] → fds.length ≤ EchoCounter.ceiling → (∀ fd ∈ fds, Descriptor fd) →
          ∀ input obs (w : IOState obs), Completes p f sp d listener fds m input w := by
  have checked := Single.checked ok
  obtain ⟨p,f,fa,setup,sp,d,unique,release,entry,width,site,model,_⟩ := Single.certified checked
  simp only [Single.verify,Bool.and_eq_true,Option.any_eq_true,decide_eq_true_eq] at checked
  obtain ⟨_,r,read,g,index,_,suffix⟩ := checked
  have dec : decodeAll bs = some r := by
    simpa only [EchoReceive.decode,decodeAll,decodeAt,packQuickEq] using read
  have req := (unique r).mp (represents dec)
  subst r
  have geq := Option.some.inj (index.symm.trans entry.fn)
  subst g
  refine ⟨p,f,fa,setup,sp,d,unique,release,entry,width,site,model,?_⟩
  intro m follows
  refine ⟨@EchoProgram.Release.all p release m follows,?_⟩
  intro listener fds pos typed nonempty bound valid input obs w
  exact completes release entry site suffix pos typed nonempty bound valid m input w

/-- Two successful accepts of the same descriptor value still create two
    distinct worker tasks. The first worker closed it before the second accept. -/
theorem witness {bs : List UInt8} (ok : Single.complete bs = true) :
    ∃ p f sp d m, ∃ w : IOState (fun _ _ => []), (∀ q, Represents bs q ↔ q = p) ∧
      @EchoProgram.AllQuestions p m ∧ Completes p f sp d 11 [17,17] m Calls.noInput w := by
  obtain ⟨p,f,_,_,sp,d,unique,_,_,_,_,⟨m,follows⟩,run⟩ := certified ok
  obtain ⟨all,execute⟩ := run m follows
  obtain ⟨rs⟩ := Machine.possible (fun _ _ => [])
  let w : IOState (fun _ _ => []) := ⟨Effects.World.finite [],rs⟩
  refine ⟨p,f,sp,d,m,w,unique,all,execute 11 [17,17] (by decide) (by decide) (by decide)
    (by decide) ?_ Calls.noInput _ w⟩
  intro fd mem
  simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at mem
  subst fd
  exact ⟨by decide,by decide⟩

#print axioms certified
#print axioms witness
end Makoto.S1.HostLive.StaticFlow.Worker.Joint.Many
