import EchoParentCheck

/-! A parent prefix through the first accept. Calls to readers and
    empty_stats are standalone executions paired with their caller
    openings and return writes. The shared setup uses the two supplied
    cell identities and allocation oracle. The task and data projections
    do not assert a simulation of a complete interleaved machine run. -/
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
variable {a : FailureSpans} {d : SetupSpans} {z : Spans}

def Entered (p : Schema.Program) (f : Func) (m : Calls.State)
    (fd : Int) (cap : Nat) (sch : Sync.Scheduler) (d : SetupSpans) (z : Spans)
    (s : Store) (w : Effects.World) (rs : Machine.Tape obs) : Prop :=
  ∃ r t v, Setup p m cap sch d s r w rs ∧
    Trace p seedPath (action m r w rs) (action m t w rs) ∧
    EchoCounter.Accepted.History f 0 t ∧ Poll t fd cap (tag cap sch) 0 ∧
    readOperand t (.Const (.Bool true)) = some (bit true,t) ∧
    Trace p (testPath z cap 0) (action m t w rs) (action m v w rs) ∧
    Poll v fd cap (tag cap sch) 0 ∧ v.locals[24]? = some (bit false) ∧
    Request p f m fd (tag cap sch) cap 0 z v w rs

def Construct (p : Schema.Program) (f : Func) (m : Calls.State)
    (fd : Int) (cap : Nat) (sch : Sync.Scheduler) (d : SetupSpans) (z : Spans)
    (s : Store) (w : Effects.World) (rs : Machine.Tape obs)
    (base : Meaning) (o : Heap.Oracle) (n : Nat) (mu count : SharedCells.Handle) : Prop :=
  letI := HostQuestions.Fixed.extend p obs base
  ∃ g u next t, p.fns[15]? = some g ∧
    Invocation p m s 15 7 w rs u next (EchoLock.stats 0 0)
      (fun _ _ _ st _ => StatsRun.Constructed p g st.live.store) ∧
    readOperand (put s 7 (EchoLock.stats 0 0)) (.Move 7) = some (EchoLock.stats 0 0,t) ∧
    Before t fd cap ∧ t.locals[7]? = some empty ∧
    EchoShared.run o mu count EchoShared.setup n [] = some (EchoShared.outcome o n mu count) ∧
    EchoShared.build o n (fun _ => none) mu count = some (EchoShared.result o n (fun _ => none) mu count) ∧
    (if o n && o (n+1) then
      EchoShared.outcome o n mu count = (n+2,.more (EchoShared.parent mu count)) ∧
      Entered p f m fd cap sch d z t u next
    else EchoShared.outcome o n mu count = (if o n then n+2 else n+1,.exit "2" []))

def Run (p : Schema.Program) (f : Func) (m : Calls.State)
    (a : FailureSpans) (d : SetupSpans) (z : Spans)
    (w : Effects.World) (rs : Machine.Tape obs) (base : Meaning)
    (sch : Sync.Scheduler) (o : Heap.Oracle) (n : Nat) (mu count : SharedCells.Handle) : Prop :=
  ∃ u next port cap, Readers p m (blank f) base w rs u next port cap ∧
    Configured (configured (blank f) port cap) port cap ∧
    let site := listenSite port
    let fd := status next site
    let v := Host.charge site.call.op u
    let tape := Machine.tail next
    ∃ s, Trace p (listenPath a fd) (action m (configured (blank f) port cap) u next) (action m s v tape) ∧
      s.locals[5]? = some (number fd .I64) ∧
      s.locals[6]? = some (bit (decide (fd < 0))) ∧
      (if fd < 0 then Failed p m s v tape else
        Before s fd cap ∧ Construct p f m fd cap sch d z s v tape base o n mu count)

theorem initialized (site : Site p f a d z) (who : Caller p f m)
    {fd : Int} {cap : Nat} (h : Before s fd cap) (sch : Sync.Scheduler)
    (w : Effects.World) (rs : Machine.Tape obs) :
    Entered p f m fd cap sch d z s w rs := by
  obtain ⟨r,t,setup,seeded,hist,next⟩ := seed who site.count h sch d w rs
  obtain ⟨v,trace,last,flag,call⟩ := first who site.count site.accept next z w rs
  exact ⟨r,t,v,setup,seeded,hist,next,by cbv,trace,last,flag,call⟩

theorem allocate (site : Site p f a d z) (who : Caller p f m)
    {fd : Int} {cap : Nat} (h : Before s fd cap) (room : 0 < m.room)
    (stats : StatsRun.Bundle p) (sch : Sync.Scheduler)
    (w : Effects.World) (rs : Machine.Tape obs) (base : Meaning)
    (o : Heap.Oracle) (n : Nat) (mu count : SharedCells.Handle) :
    Construct p f m fd cap sch d z s w rs base o n mu count := by
  letI := HostQuestions.Fixed.extend p obs base
  obtain ⟨g,u,next,t,fn,call,move,ready,hole⟩ := create who room site.stats stats h w rs
  refine ⟨g,u,next,t,fn,call,move,ready,hole,EchoShared.setupResult o n mu count,
    EchoShared.setupValues mu count o n rfl rfl,?_⟩
  split
  · rename_i both
    obtain ⟨start,last⟩ := Bool.and_eq_true_iff.mp both
    exact ⟨by simp [EchoShared.outcome,start,last],initialized site who ready sch u next⟩
  · rename_i absent
    cases first : o n <;> cases second : o (n+1) <;>
      simp [EchoShared.outcome,first,second] at absent ⊢

theorem execute (site : Site p f a d z) (release : EchoProgram.Release p)
    (stats : StatsRun.Bundle p) (base : Meaning) (eqs : Follows p base)
    (b : Budget) (depth : 2 ≤ b.depth) (input : Calls.Oracle)
    (w : Effects.World) (rs : Machine.Tape obs) (sch : Sync.Scheduler)
    (o : Heap.Oracle) (n : Nat) (mu count : SharedCells.Handle) :
    Run p f (active f b input) a d z w rs base sch o n mu count := by
  obtain ⟨_,who,h,open4,open26⟩ := site.start b input
  have room : 0 < (active f b input).room := by simp [active,Calls.boot]; omega
  obtain ⟨u,next,port,cap,reads,config⟩ := configure who room site.port site.limit
    release.program.evidence.listen.2 release.program.evidence.limit.2 eqs h open4 open26 w rs
  obtain ⟨t,trace,fd,flag,ok⟩ := listen who site.listen config a u next
  refine ⟨u,next,port,cap,reads,config,t,trace,fd,flag,?_⟩
  split
  · exact failStep who rfl site.print site.line _ _ _
  · rename_i good
    have ready := ok (Int.not_lt.mp good)
    exact ⟨ready,allocate site who ready room stats sch _ _ base o n mu count⟩

def combined (bs : List UInt8) := verifyBytes bs && Worker.together bs

theorem certified {bs : List UInt8} (ok : combined bs = true) :
    ∃ p f a d z, (∀ q, Represents bs q ↔ q = p) ∧ Worker.Service p ∧ Site p f a d z ∧
      (∃ base, Follows p base) ∧
      ∀ base, Follows p base → ∀ b : Budget, 2 ≤ b.depth →
        ∀ input w obs (rs : Machine.Tape obs) sch o n mu count,
          Run p f (active f b input) a d z w rs base sch o n mu count := by
  obtain ⟨yes,all⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨p,_,unique,f,a,d,z,site⟩ := fromBytes yes
  obtain ⟨q,id,service⟩ := Worker.service all
  have same := (unique q).mp ((id q).mpr rfl)
  subst q
  have proof := service.boundaries.questions
  exact ⟨p,f,a,d,z,unique,service,site,proof.program.evidence.model,
    fun base eqs b depth input w _ rs => execute site proof service.boundaries.counters
      base eqs b depth input w rs⟩

#print axioms execute
#print axioms certified
end Makoto.S1.HostLive.StaticFlow.EchoParent
