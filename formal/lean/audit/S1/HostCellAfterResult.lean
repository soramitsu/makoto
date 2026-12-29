import HostCellAfterAction

/-! A complete count update must reach the actual shift at site 44
    or the actual recording lock at site 47. The clock and the
    branch determine which instruction could have been refused. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open WorkerTurn (Config Mem)
open EchoWriteback (countOps countPath failure addition short)
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192

open Worker (IOState)

def LockAt (body : EchoStart.Body) : Prop :=
  ∃ span, Raw.machine.fetch ⟨body.loop.body,16⟩ =
    some (⟨EchoLock.kind,47,span⟩,⟨body.loop.body,17⟩)

variable {p : Schema.Program} {f frame sender shift : Func} {body : EchoStart.Body}
    {inner : EchoHandoff.Inner} {next j l : Span} {sp : EchoFrameCall.Spans}
    {w v a : Start} {z : IOState emptyObs} {q r : Positive.Suspended} {x : Route}
    {sent fuel : Nat} {s t mid : Store} {b : Raw.Budget} {base : Meaning} {record : Raw.Full.Value}
    {bs : List UInt8} {chain : Chain}

theorem sites (inspected : Decision.inspect bs = some (p,chain)) (ok : Nested.check p = true)
    (point : EchoHandoff.Bridge p f frame sender body next sp inner) :
    LockAt body ∧ ∃ a b, Source inner a b := by
  obtain ⟨_,_,_,_,shape,atLock⟩ := Complete.verified inspected (Bool.and_eq_true_iff.mp ok).1
  simp only [Worker.Inner.verify,Bool.and_eq_true] at shape
  obtain ⟨_,_,j,l,write⟩ := EchoWriteback.verified shape.1.1.2
  cases Option.some.inj (point.call.worker.symm.trans write.worker)
  obtain ⟨same,_⟩ := Decision.inspectSound inspected
  obtain ⟨u,_,x,stmt,_,_,_,_,_,_,checked,link⟩ := EchoExit.checked atLock
  have up := (same u).mp ((checked u).mpr rfl)
  subst u
  cases Option.some.inj (point.call.worker.symm.trans link.lock.fn)
  have loc := link.lock.place
  rw [EchoLockStep.position,point.worker.body] at loc
  have whereAt : some (EchoLockStep.Point.mk body.code body.loop.raw) = some x := loc
  cases whereAt
  have read := link.lock.fetched
  rw [link.site] at read
  exact ⟨⟨_,read⟩,j,l,source point write⟩

theorem nextSite (src : Source x.inner x.j x.l) (lock : LockAt x.body) (stops : Bool) :
    place Raw.machine (x.finish stops).live.stack = if stops then 47 else 44 := by
  cases stops
  · obtain ⟨loc,hit⟩ := fetched (i := 6) (site := 44) (k := EchoWriteback.shiftKind) src rfl
    have read : Raw.machine.fetch ⟨x.inner.body,15⟩ =
        some (⟨EchoWriteback.shiftKind,44,loc⟩,⟨x.inner.body,16⟩) := by
      change x.inner.body[15]? = _ at hit
      simp [Raw.machine,Raw.advance,hit]
    simp only [Route.finish,EchoStart.cursor,Bool.false_eq_true,if_false,Complete.pending,
      Raw.Full.place,read,Option.map_some,Option.getD_some]
  · obtain ⟨loc,hit⟩ := lock
    simp only [Route.finish,EchoStart.cursor,if_true,EchoStart.Body.inside,
      Raw.Full.place,hit,Option.map_some,Option.getD_some]

def Outcome (p : Schema.Program) (w : Start) (r : Positive.Suspended) (x : Route)
    (a : Start) (z : IOState emptyObs) (mid : Store) (sent : Nat) : Prop :=
  let stops := decide (sent < Parser.length w)
  (∃ c m, execute p a = some (.cutoff c m) ∧ Halt x stops a.data.host c m ∧
      Held w z (resume a c m) ∧ action p r = .fault .limit) ∨
  (∃ y, action p r = .next y ∧ execute p a = some (.done y.ctrl y.data.host) ∧
      y.ctrl = x.finish stops ∧ y.ctrl.ticks ≤ 64 ∧
      y.ctrl.ticks = a.ctrl.ticks + cost stops ∧
      Held w z y ∧ store y = mid ∧
      (store y).locals[17]? = some (number sent .U64) ∧
      (store y).locals[18]? = some (bit stops) ∧
      ((sent < Parser.length w ∧ place Raw.machine y.ctrl.live.stack = 47) ∨
       (sent = Parser.length w ∧ place Raw.machine y.ctrl.live.stack = 44)))

theorem updateCount
    (worker : p.fns[7]? = some f) (src : Source x.inner x.j x.l) (lock : LockAt x.body)
    (count : Counted p sender w v j l base b fuel z s mid sent record)
    (start : Nested.action p r = .next a)
    (ctrl : a.ctrl = x.here 0) (clock : x.clock ≤ 64)
    (mem : a.data.host = Nested.returned v s record sent z) (held : Held w z a) :
    Outcome p w r x a z mid sent := by
  let stops := decide (sent < Parser.length w)
  let out : Mem := ⟨HostLive.Machine.put v.data.host.calls mid,z.world,z.tape⟩
  have trace : EchoReceive.Trace p (countPath x.j x.l stops) a.data.host out := by
    rw [mem]
    exact reframe count.update _ _
  have initial : EchoWriteback.Entry (store a) (Complete.buffer w) (Positive.used w)
      (Parser.length w) sent 0 := by
    rw [store,mem]
    exact count.entry
  have result := control src clock trace f
  have observed := runAt worker initial
  rw [ctrl] at observed
  have parents : a.ctrl.saved = x.saved := by rw [ctrl]; rfl
  rcases result with ⟨c,m,ran,halt⟩|⟨within,ran⟩
  · have finish := observed.trans ran
    exact .inl ⟨c,m,finish,halt,preserved held halt.stable (halt.saved.trans parents.symm),
      by simp [action,start,finish]⟩
  · have finish := observed.trans ran
    let y := resume a (x.finish stops) out
    have stable : Stable a.data.host out := by
      rw [mem]
      exact ⟨mid,rfl,count.counted.before 1 (by decide),count.counted.before 2 (by decide)⟩
    have values : Held w z y := preserved held stable parents.symm
    have same : store y = mid := rfl
    refine .inr ⟨y,by simp [action,start,finish,y],finish,rfl,within,?_,values,same,?_,
      count.counted.stopped,?_⟩
    · rw [ctrl]; rfl
    · rw [same]
      simpa only [Nat.zero_add] using count.counted.total
    · have whereAt := nextSite src lock stops
      by_cases stop : sent < Parser.length w
      · exact .inl ⟨stop,by simpa only [y,resume,stops,decide_eq_true stop,if_true] using whereAt⟩
      · have le := count.entry.pending
        exact .inr ⟨by omega,by simpa only [y,resume,stops,decide_eq_false stop,Bool.false_eq_true,
          if_false] using whereAt⟩

#print axioms sites
#print axioms nextSite
#print axioms updateCount
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After
