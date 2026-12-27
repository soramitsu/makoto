import EchoParentWorker

/-! Join the checked parent and worker on the same decoded program.
    A reply error retries with the prior counter. A socket reaches
    the spawn boundary with the installed cells and the parent's tag.
    The worker prefix applies to every grant. A denial has no child. -/
namespace Makoto.S1.HostLive.StaticFlow.EchoParent
open Schema Raw Raw.Full Raw.Full.Goal
open EchoReceive (put putOther copy numberLive bitLive)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {m : Calls.State} {s t : Store}
    {obs : Machine.Obs} {w : Effects.World} {rs : Machine.Tape obs} {v : Full.Value}
    {i j : Nat} {x y : Int}


open EchoReceive (Trace)
variable {fd task : Int} {cap n : Nat} {a : FailureSpans} {d : SetupSpans} {z : Spans}
    {b : EchoStart.Body} {sp : Schema.Span} {base : Meaning} {sch : Sync.Scheduler}
    {o : Heap.Oracle} {c : Cells}

theorem acceptedPositive (rs : Machine.Tape obs) (fd : Int)
    (h : 0 ≤ status rs (acceptSite fd)) : 1 ≤ status rs (acceptSite fd) := by
  have statusRange := (rs 0 (acceptSite fd)).property.1.2
  change (-4095 ≤ status rs (acceptSite fd) ∧ status rs (acceptSite fd) ≤ -1) ∨
    1 ≤ status rs (acceptSite fd) at statusRange
  omega

def Routed (p : Schema.Program) (f g : Func) (b : EchoStart.Body) (sp : Schema.Span)
    (c : Cells) (m : Calls.State) (fd task : Int) (cap n : Nat) (z : Spans) (s : Store)
    (w : Effects.World) (rs : Machine.Tape obs) : Prop :=
  let socket := status rs (acceptSite fd)
  let parent := c.parent socket task
  ∃ t, Trace p (replyPath z socket) (action m s w rs)
      (action m t (Host.charge (acceptSite fd).call.op w) (Machine.tail rs)) ∧
    Poll t fd cap task n ∧ t.locals[27]? = some (number socket .I64) ∧
    Data.inRange .I64 socket = true ∧
    ((socket < 0 ∧ EchoCounter.accepted n (number socket .I64) = .accept n) ∨
     (1 ≤ socket ∧ EchoCounter.accepted n (number socket .I64) = .fork (EchoCounter.increment n) ∧
       ∃ u, EchoCounter.Accepted.tick f t = .ok u ∧ Poll u fd cap task (EchoCounter.increment n) ∧
         Fork p c socket task u ∧
         ∀ oracle cursor,
           EchoShared.cloneArgs parent.slots oracle cursor =
             some (cursor,EchoShared.values c.mu c.atom socket task,parent.slots) ∧
           EchoTransfer.launch p oracle cursor c.counterTag parent ⟨socket,none⟩ =
             some (EchoDetach.failure parent,none) ∧
           ∀ i, ∃ child,
             EchoTransfer.launch p oracle cursor c.counterTag parent ⟨socket,some i⟩ =
               some (parent,some child) ∧ Receives p g b sp c socket task child))

theorem Request.route (req : Request p f m fd task cap n z s w rs)
    (ok : EchoTransfer.check p = true) (wake : Data.inRange .U64 task = true)
    (point : EchoStart.Worker p g b sp) (c : Cells) :
    Routed p f g b sp c m fd task cap n z s w rs := by
  obtain ⟨t,trace,poll,slot,signed,reply⟩ := req
  refine ⟨t,trace,poll,slot,signed,?_⟩
  rcases reply with fail | ⟨nonneg,done,u,advance,after,conn⟩
  · exact .inl fail
  · have shared := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
    have h : Fork p c (status rs (acceptSite fd)) task u :=
      ⟨conn,after.parent,nonneg,signed,wake,parentReady shared c signed wake⟩
    refine .inr ⟨acceptedPositive rs fd nonneg,done,u,advance,after,h,?_⟩
    intro oracle cursor
    obtain ⟨deny,grant⟩ := h.detach ok oracle cursor
    exact ⟨(h.operands oracle cursor).2.2.1,deny,fun i => ⟨_,grant i,h.start point⟩⟩

theorem Request.fork (req : Request p f m fd task cap n z s w rs)
    (ok : EchoTransfer.check p = true) (wake : Data.inRange .U64 task = true)
    (valid : 0 ≤ status rs (acceptSite fd)) (c : Cells) :
    let socket := status rs (acceptSite fd)
    ∃ t u, Trace p (replyPath z socket) (action m s w rs)
      (action m t (Host.charge (acceptSite fd).call.op w) (Machine.tail rs)) ∧
      EchoCounter.accepted n (number socket .I64) = .fork (EchoCounter.increment n) ∧
      EchoCounter.Accepted.tick f t = .ok u ∧ Poll u fd cap task (EchoCounter.increment n) ∧
      Fork p c socket task u := by
  obtain ⟨t,trace,_,_,signed,reply⟩ := req
  rcases reply with ⟨neg,_⟩ | ⟨nonneg,done,u,advance,after,conn⟩
  · exact False.elim ((Int.not_lt.mpr valid) neg)
  · have shared := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
    exact ⟨t,u,trace,done,advance,after,conn,after.parent,nonneg,signed,wake,
      parentReady shared c signed wake⟩

def Served (p : Schema.Program) (f g : Func) (b : EchoStart.Body) (sp : Schema.Span)
    (c : Cells) (m : Calls.State) (a : FailureSpans) (d : SetupSpans) (z : Spans)
    (w : Effects.World) (rs : Machine.Tape obs) (base : Meaning)
    (sch : Sync.Scheduler) (o : Heap.Oracle) (n : Nat) : Prop :=
  letI := HostQuestions.Fixed.extend p obs base
  ∃ u next port cap, Readers p m (blank f) base w rs u next port cap ∧
    let site := listenSite port
    let fd := status next site
    let v := Host.charge site.call.op u
    let tape := Machine.tail next
    ∃ s, Trace p (listenPath a fd) (action m (configured (blank f) port cap) u next) (action m s v tape) ∧
      s.locals[5]? = some (number fd .I64) ∧
      (if fd < 0 then Failed p m s v tape else
        ∃ init y tail t, p.fns[15]? = some init ∧
          Invocation p m s 15 7 v tape y tail (EchoLock.stats 0 0)
            (fun _ _ _ st _ => StatsRun.Constructed p init st.live.store) ∧
          readOperand (put s 7 (EchoLock.stats 0 0)) (.Move 7) = some (EchoLock.stats 0 0,t) ∧
          Before t fd cap ∧
          EchoShared.run o c.mu c.atom EchoShared.setup n [] =
            some (EchoShared.outcome o n c.mu c.atom) ∧
          (if o n && o (n+1) then
            EchoShared.build o n (fun _ => none) c.mu c.atom =
              some (n+2,none,EchoShared.install (fun _ => none) c.mu c.atom) ∧
            ∃ r q j, Setup p m cap sch d t r y tail ∧
              Trace p seedPath (action m r y tail) (action m q y tail) ∧
              EchoCounter.Accepted.History f 0 q ∧ Poll q fd cap (tag cap sch) 0 ∧
              readOperand q (.Const (.Bool true)) = some (bit true,q) ∧
              Trace p (testPath z cap 0) (action m q y tail) (action m j y tail) ∧
              Poll j fd cap (tag cap sch) 0 ∧ j.locals[24]? = some (bit false) ∧
              Routed p f g b sp c m fd (tag cap sch) cap 0 z j y tail
          else EchoShared.outcome o n c.mu c.atom = (if o n then n+2 else n+1,.exit "2" [])))

theorem Run.serve (h : Run p f m a d z w rs base sch o n c.mu c.atom)
    (ok : EchoTransfer.check p = true) (point : EchoStart.Worker p g b sp) :
    Served p f g b sp c m a d z w rs base sch o n := by
  obtain ⟨u,next,port,limit,readers,_,s,trace,listener,_,setup⟩ := h
  refine ⟨u,next,port,limit,readers,s,trace,listener,?_⟩
  split at setup
  · rename_i negative
    rw [if_pos negative]
    exact setup
  · rename_i listening
    rw [if_neg listening]
    obtain ⟨_,init,y,tail,t,fn,inv,read,before,_,ran,build,result⟩ := setup
    refine ⟨init,y,tail,t,fn,inv,read,before,ran,?_⟩
    split at result
    · rename_i both
      rw [if_pos both]
      obtain ⟨start,last⟩ := Bool.and_eq_true_iff.mp both
      obtain ⟨_,r,q,j,entered,seeded,hist,poll,guarded,tested,ready,flag,req⟩ := result
      refine ⟨?_,r,q,j,entered,seeded,hist,poll,guarded,tested,ready,flag,
        req.route ok (tagFits limit sch) point c⟩
      simpa only [EchoShared.result,start,last,if_true] using build
    · rename_i denial
      rw [if_neg denial]
      exact result

def connected (bs : List UInt8) := combined bs && EchoStart.verifyBytes bs

theorem linked {bs : List UInt8} (ok : connected bs = true) :
    ∃ p f a d z g b sp, (∀ q, Represents bs q ↔ q = p) ∧ Worker.Service p ∧ Site p f a d z ∧
      EchoTransfer.check p = true ∧ EchoStart.Worker p g b sp ∧ (∃ base, Follows p base) ∧
      ∀ base, Follows p base → ∀ budget : Budget, 2 ≤ budget.depth →
        ∀ input w obs (rs : Machine.Tape obs) sch o n c,
          Served p f g b sp c (active f budget input) a d z w rs base sch o n := by
  obtain ⟨parent,child⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨p,f,a,d,z,unique,service,site,model,all⟩ := certified parent
  obtain ⟨q,_,id,g,b,sp,point⟩ := EchoStart.checked child
  have same := (unique q).mp ((id q).mpr rfl)
  subst q
  have transfer : EchoTransfer.check p = true :=
    (Bool.and_eq_true_iff.mp service.boundaries.questions.program.parent).2
  exact ⟨p,f,a,d,z,g,b,sp,unique,service,site,transfer,point,model,
    fun base eqs budget depth input w obs rs sch o n c =>
      (all base eqs budget depth input w obs rs sch o n c.mu c.atom).serve transfer point⟩

#print axioms Request.fork
#print axioms Request.route
#print axioms Run.serve
#print axioms linked
end Makoto.S1.HostLive.StaticFlow.EchoParent
