import HostCellShiftWorker

/-! Shift a counted full frame for arbitrary remaining step limits
    at sufficient call depth. The proof is conditional on that
    count, including the live worker argument and its remaining
    host input. The release-clock cutoff is a separate theorem. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.Shift
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open WorkerTurn (Config Mem)
open EchoWriteback (shiftKind usedOps usedPath)
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192

open Worker (IOState)

variable {p : Schema.Program} {f g frame sender : Func} {x : Route} {m : Calls.State} {s mid : Store}
    {b total : Raw.Budget} {xs ys : List Int} {u k acc threshold : Nat}
    {code : Raw.Block} {out : Calls.Good} {z : IOState emptyObs}
    {body : EchoStart.Body} {inner : EchoHandoff.Inner} {next : Span} {sp : EchoFrameCall.Spans}
    {bs : List UInt8} {chain : Chain}

theorem completed (actual : Outcome p g x m s mid z xs u k acc threshold code total)
    (enough : (before x).ticks + 1 + threshold + 4 ≤ total.steps) :
    let b := residual x total
    ∃ ys out t, Returned p b (parent x) code m.input xs ys u k out ∧
      Updated p (frames m b) s mid z xs ys u k acc out t ∧
      Raw.run Raw.machine p total (after x out.state.ticks) (replies (u-k)) =
        (.running,again x out.state.ticks (u-k)) ∧
      (u = k → place Raw.machine (again x out.state.ticks (u-k)).live.stack = 47) ∧
      (k < u → (again x out.state.ticks (u-k)).live = Complete.pending x.body x.inner 0) := by
  obtain ⟨_,_,_,⟨short,_⟩|⟨_,ys,o,t,run,within,written,_,next⟩⟩ := actual
  · simp only [residual] at short; omega
  · have paid : (after x o.state.ticks).ticks + 4 ≤ total.steps := by
      change (before x).ticks + 1 + o.state.ticks + 4 ≤ total.steps
      omega
    rw [if_pos paid] at next
    exact ⟨ys,o,t,run,written,next.1,fun eq => next.2.1 (by omega),fun less => next.2.2 (by omega)⟩

def Resumes (p : Schema.Program) (body : EchoStart.Body) (inner : EchoHandoff.Inner)
    (m : Calls.State) (s mid : Store) (z : IOState emptyObs)
    (xs : List Int) (u k acc : Nat) (saved : EchoStart.Saved) (clock : Nat) : Prop :=
  ∃ g j l code depth steps,
    let x : Route := ⟨body,inner,j,l,saved,clock⟩
    p.fns[6]? = some g ∧ g.body = some code ∧ 0 < depth ∧
    ∀ total : Raw.Budget, (before x).ticks < total.steps →
      saved.length+1+depth ≤ total.depth →
      Outcome p g x m s mid z xs u k acc steps code total

theorem fromBytes (inspected : Decision.inspect bs = some (p,chain)) (ok : Nested.check p = true)
    (point : EchoHandoff.Bridge p f frame sender body next sp inner)
    (ready : EchoBuffer.Ready xs u) (active : m.live.fid = 7) (views : m.live.views = [])
    (entry : EchoWriteback.Entry s xs u k k acc)
    (count : EchoWriteback.Counted s mid xs u k k acc)
    (z : IOState emptyObs) (saved : EchoStart.Saved) (clock : Nat) :
    Resumes p body inner m s mid z xs u k acc saved clock := by
  obtain ⟨_,_,move,_,verified,_⟩ := Complete.verified inspected (Bool.and_eq_true_iff.mp ok).1
  obtain ⟨same,_⟩ := Decision.inspectSound inspected
  obtain ⟨lock,_⟩ := sites inspected ok point
  simp only [Worker.Inner.verify,Bool.and_eq_true,Option.any_eq_true,
    Option.isNone_iff_eq_none] at verified
  obtain ⟨⟨⟨_,write⟩,_⟩,copy,slot,ordinary,sig⟩ := verified
  obtain ⟨_,g,j,l,site⟩ := EchoWriteback.verified write
  cases Option.some.inj (point.call.worker.symm.trans site.worker)
  have equal := Option.some.inj (slot.symm.trans site.target.found)
  subst copy
  let x : Route := ⟨body,inner,j,l,saved,clock⟩
  have input : Input p f g x m s mid xs u k acc :=
    ⟨source point site,lock,⟨site.worker,active,views,site.types⟩,site,ordinary,sig,ready,entry,count⟩
  obtain ⟨code,depth,steps,fn,space,run⟩ := worker input (EchoTyped.shifts same move) z
  exact ⟨g,j,l,code,depth,steps,site.target.found,fn,space,run⟩

variable {w parent child : Start} {t : Store} {q r : Positive.Suspended}

theorem full (inspected : Decision.inspect bs = some (p,chain)) (ok : Nested.check p = true)
    (dispatch : Child.Dispatch p f body parent root.budget cells 1 0 child w)
    (call : Complete.SentTo p f sender w body inner t q r)
    (reached : Reached p sender body inner w q r) (a : Start)
    (done : After.action p r = .next a) (place44 : place Raw.machine a.ctrl.live.stack = 44) :
    ∃ v s z clock, Parser.action p q = .next v ∧ a.ctrl.ticks = clock + 6 ∧
      Resumes p body inner v.data.host.calls s (store a) z
        (Complete.buffer w) (Positive.used w) (Parser.length w) 0 w.ctrl.saved clock := by
  rcases reached with ⟨_,cut,_⟩|
    ⟨v,y,j,l,base,b,fuel,z,s,mid,sent,record,d,e,parser,_,_,count,_,_,_,_,_,_,_,result⟩
  · rw [done] at cut; contradiction
  rcases result with ⟨_,_,_,_,_,cut⟩|⟨a',fin,_,_,_,charge,_,same,_,_,choice⟩
  · rw [done] at cut; contradiction
  cases Tasks.Action.next.inj (done.symm.trans fin)
  rcases choice with ⟨_,wrong⟩|⟨rfl,_⟩
  · rw [place44] at wrong; contradiction
  obtain ⟨_,_,_,old,_,_,point,act,back,_,entry⟩ := call
  rw [parser] at act
  cases act
  have active : v.data.host.calls.live.fid = 7 := by
    rw [back.host,Parser.back,Parser.context,dispatch.service]
  have views : v.data.host.calls.live.views = [] := by
    rw [back.host,Parser.back,Parser.context,dispatch.service]
  refine ⟨v,EchoFrameCall.restored s record (Parser.length w),z,y.ctrl.ticks,parser,?_,?_⟩
  · simpa only [cost,decide_eq_false (Nat.lt_irrefl _),Bool.false_eq_true,if_false] using charge
  · rw [same]
    exact fromBytes inspected ok point entry.line.ready active views count.entry count.counted z _ _

#print axioms completed
#print axioms fromBytes
#print axioms full
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.Shift
