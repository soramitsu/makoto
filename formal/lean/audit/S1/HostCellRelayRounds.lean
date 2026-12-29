import HostCellRelayLock
import HostCellContinuousPlay

/-! Every accepted sequence of worker turns either keeps the original
    shared rights separate from ordinary memory or ends with a unit
    result after releasing the entire frame. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Relay
open Schema Raw.Full Raw.Full.Goal SharedCells Mutex.Accept
open Mutex (Start Table)
open Mutex.Accept.WorkerTurn (Config Mem)
open HostReserve.VC.Package.Echo.Parent
open EchoParent (Cells)
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {b : Raw.Budget} {n : Nat}
    {k : List (Raw.Frame Raw.Window)} {d : Continuous.Counter}
    {a u : Table} {w : Start} {c : Cells}

private theorem counterInput (ready : Guarded p f k c w) (ok : Continuous.counter p b n w = some d) :
    d.before.aux = w.aux ∧ d.before.ctrl.live.fid = 7 ∧
    Continuous.run p f b n w.ctrl w.data.host = some (d.before.ctrl,d.before.data.host) := by
  simp only [Continuous.counter,ready.lookup,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff,Calls.guarded,Bool.and_eq_true] at ok
  obtain ⟨_,_,go⟩ := ok
  split at go <;> try contradiction
  simp only [Option.bind_eq_some_iff,Prod.exists] at go
  obtain ⟨ctrl,mem,ran,done⟩ := go
  split at done <;> try contradiction
  simp only [Option.bind_eq_some_iff,Prod.exists,Calls.guarded,beq_iff_eq,
    Option.isNone_iff_eq_none] at done
  obtain ⟨stmt,next,fetch,_,⟨⟨⟨who,_⟩,_⟩,_⟩,done⟩ := done
  split at done <;> try contradiction
  split at done <;> try contradiction
  simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at done
  obtain ⟨_,_,rfl⟩ := done
  exact ⟨rfl,who,ran⟩

theorem counted (ready : Guarded p f k c w) (ok : Continuous.counter p b n w = some d)
    (x : Int) : Guarded p f k c (d.k 35 (EchoCounter.word x)) := by
  obtain ⟨same,atWorker,ran⟩ := counterInput ready ok
  obtain ⟨_,_,_,cur,tail,stmt,next,_,_,top,fetched,site,_,_,go,after,_⟩ := Continuous.located ok
  have held := same.trans ready.held
  have seen := along (i := 1) (h := c.mu) ready.lookup rfl ready.tracking ran
  have none : FixedSlots.pending f d.before.ctrl.live.stack = none := by
    rw [top,FixedSlots.pending,fetched]
    unfold EchoCounter.recognize at site
    split at site <;> first | rfl | contradiction
  refine ⟨ready.lookup,?_,ready.roots,held,?_⟩
  · change Watching p f 7 k (EchoClosure.handles c.mu c.atom) d.after
    rw [after]
    exact seen.continues (i := 1) (h := c.mu) rfl (fun _ => none) go
  intro i occupied
  change (d.before.aux i).isSome = true at occupied
  rw [held] at occupied
  have mem : i ∈ FixedSlots.roots f := by
    apply (ready.roots i).mp
    match i with
    | 0 | _+3 => contradiction
    | 1 | 2 => rfl
  have different : 35 ≠ i := by rintro rfl; contradiction
  have path := Continuous.traced ran
  have shape := path.post
  have idx := path.finish.current.symm.trans atWorker
  change Calls.shape p d.before.data.host.calls = true at shape
  simp only [Calls.shape,Calls.State.acts,List.all_cons,idx,ready.lookup,Bool.and_eq_true] at shape
  change ((store d.before).locals.set 35 (EchoCounter.word x))[i]? = _
  rw [List.getElem?_set_ne different]
  exact emptyAt shape.1 mem

theorem released {z : Config} (ready : Guarded p f k c w)
    (ok : Continuous.endAt p b w = some z) :
    WorkerTurn.release f w.aux = some (fun _ => none) := by
  obtain ⟨_,_,_,_,g,_,_,_,_,_,slots,atG,_,release,_⟩ := Continuous.returned ok
  cases Option.some.inj (ready.lookup.symm.trans atG)
  rw [release]
  apply congrArg some
  rw [WorkerTurn.release] at release
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at release
  obtain ⟨_,_,rest⟩ := release
  split at rest <;> try contradiction
  simp only [Option.bind_eq_some_iff,Calls.guarded,beq_iff_eq] at rest
  obtain ⟨_,_,_,rfl,rest⟩ := rest
  split at rest <;> try contradiction
  simp only [Option.bind_eq_some_iff,Calls.guarded,Option.pure_def,
    Option.some.injEq] at rest
  obtain ⟨_,_,_,rfl,rfl⟩ := rest
  rw [ready.held]
  funext j
  match j with
  | 0 | 1 | 2 | _+3 => rfl

def Outcome (p : Schema.Program) (f : Func) (k : List (Raw.Frame Raw.Window)) (c : Cells)
    (b : Raw.Budget) (u : Table) :=
  (∃ q, u.tasks.read 2 = some (.live 14 q) ∧ Guarded p f k c q) ∨
  (u.tasks.read 2 = some (.done 14 Raw.Full.unit) ∧
    ∃ q z, Guarded p f k c q ∧ Continuous.endAt p b q = some z ∧
      WorkerTurn.release f q.aux = some (fun _ => none))

theorem turn (ready : Guarded p f k c w) (live : a.tasks.read 2 = some (.live 14 w))
    (ok : Continuous.Rounds.next p b a = some u) : Outcome p f k c b u := by
  obtain ⟨_,here,event⟩ := (Continuous.Rounds.turn ok).event
  cases Option.some.inj (live.symm.trans here)
  cases event with
  | record proof =>
    obtain ⟨_,_,current,after⟩ := locked ready proof
    exact .inl ⟨_,current,after⟩
  | increment lookup _ _ _ _ thread =>
    exact .inl ⟨_,thread,counted ready lookup _⟩
  | returned ran done =>
    refine .inr ⟨?_,_,_,ready,ran,released ready ran⟩
    rw [done]
    rfl

theorem repeated (start : Outcome p f k c b a) (ok : Continuous.Rounds.trace p b n a = some u) :
    Outcome p f k c b u := by
  induction n generalizing a with
  | zero => cases ok; exact start
  | succ n ih =>
    rw [Continuous.Rounds.trace] at ok
    obtain ⟨next,step,rest⟩ := Option.bind_eq_some_iff.mp ok
    rcases start with ⟨_,live,watch⟩|⟨done,_⟩
    · exact ih (turn watch live step) rest
    rw [(Continuous.Rounds.finish done).1] at step
    contradiction

theorem workerRounds [Meaning] {out : Out} {body : EchoStart.Body} {sp : Span} {x y : Int}
    (launch : EchoParent.Launch.Delivered p g out c x y)
    (point : EchoStart.Worker p f body sp) (source : Start)
    (space : 0 < b.steps ∧ 1 < b.depth) :
    ∃ child worker,
      dispatch p g 4 (EchoParent.Launch.versions g) (EchoParent.Launch.input g)
        (c.cloned x y) 35 14 EchoParent.captures 7 (echo c x y) b source = some (child,worker) ∧
      Result p (c.cloned x y) (request c x y) 7 (echo c x y) b source child worker ∧
      ∀ (total : Raw.Budget) (tape : HostLive.Machine.Tape emptyObs) (a : Table)
        (r : Nat) (u : Table),
        a.tasks.read 2 = some (.live 14 (Continuous.beginWorker total worker tape)) →
        Continuous.Rounds.trace p total r a = some u →
        Outcome p f worker.ctrl.saved c total u := by
  obtain ⟨child,worker,issued,checked,done⟩ := echoDispatch launch point source space
  have live := delivered point done
  refine ⟨child,worker,issued,checked,?_⟩
  intro total tape table rounds result present run
  have keep : Guarded p f worker.ctrl.saved c (Continuous.beginWorker total worker tape) :=
    ⟨live.lookup,live.tracking,live.roots,live.held,live.separate⟩
  exact repeated (.inl ⟨_,present,keep⟩) run


open Nested.After
open Worker.Joint.Single (cells)

private theorem joinPath {m : Mutex.Machine} {a u t : Choices.State}
    (prior : Tasks.Reachable m a u) (steps : Tasks.Reachable m u t) : Tasks.Reachable m a t := by
  induction steps with
  | refl => exact prior
  | step _ move ih => exact .step ih move

theorem fromBytes {bs : List UInt8} {chain : Mutex.Chain}
    (inspected : Decision.inspect bs = some (p,chain)) :
    (∀ v, Raw.Represents bs v ↔ v = p) ∧
    ∃ launch z child w accept f body,
      Child.Dispatch p f body z root.budget cells 1 0 child w ∧
      Guarded p f w.ctrl.saved cells w ∧
      let r := resultPool (incoming chain grant launch) z child true
      let left := r.resume 2 14 w
      let right := (r.resume 1 10 (Choices.held z true accept)).resume 2 14 w
      ∀ table, table = left ∨ table = right →
        Tasks.Reachable (PostCount.machine p) (.running chain.firstPool) (.running table) ∧
        table.tasks.read 2 = some (.live 14 w) ∧
        ∀ total tape n u, let start := Continuous.beginWorker total w tape
          let active := table.resume 2 14 start
          Continuous.Rounds.trace p total n active = some u →
          Continuous.Rounds.Replay p total n active u ∧
          Outcome p f w.ctrl.saved cells total u := by
  letI : Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  obtain ⟨same,launch,z,child,_,_,accept,checked,_⟩ := Decision.inspectSound inspected
  obtain ⟨_,input⟩ := checked.inspect
  obtain ⟨_,_,fn⟩ := checked.launchFn
  obtain ⟨_,refused⟩ := checked.refused
  obtain ⟨_,granted⟩ := checked.granted
  obtain ⟨before,f,body,_,w,worker,d,rows⟩ :=
    Choices.exhaustive (o := grant) input fn rfl rfl refused granted
      (Positive.handle p (Complete.action p (PostCount.action p)))
  have live := delivered worker d
  refine ⟨same,launch,z,child,w,accept,f,body,d,live,?_⟩
  intro r left right table either
  refine ⟨?_,?_,?_⟩
  · rcases either with rfl|rfl
    · exact joinPath before (Choices.reachable rows .childFirst).1
    · exact joinPath before (Choices.reachable rows .together).1
  · rcases either with rfl|rfl <;> rfl
  intro total tape n u start active run
  have keep : Guarded p f w.ctrl.saved cells start :=
    ⟨live.lookup,live.tracking,live.roots,live.held,live.separate⟩
  exact ⟨Continuous.Rounds.play run,repeated (.inl ⟨start,rfl,keep⟩) run⟩

#print axioms counted
#print axioms released
#print axioms turn
#print axioms repeated
#print axioms workerRounds
#print axioms fromBytes
end Makoto.S1.HostLive.StaticFlow.CellStep.Relay
