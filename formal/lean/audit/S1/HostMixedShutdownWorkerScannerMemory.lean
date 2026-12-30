import HostMixedShutdownWorkerScannerLift

/-! A private parser run and an actual nested parser run share their
    live store, view indices, tests and effect checks. A successful
    return in the private run executes Calls.answer against the actual
    suspended worker in the nested run. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Scan.Nested
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

/-- The spare call room can be nonzero at parser depth. -/
structure Context where
  slack : Nat
  caller : Frame
  below : List Frame
  worker : Calls.Act
  saved : List Calls.Act
  input : Calls.Oracle
  world : Effects.World
  tape : HostLive.Machine.Tape emptyObs

def alone (x : Context) (b : Raw.Budget) (s : Store) : Calls.State :=
  ⟨⟨20,s,[0],[],none⟩,x.input,[],b.depth-1⟩

def stack (x : Context) (s : Store) : Calls.State :=
  ⟨⟨20,s,[0],[],some 22⟩,x.input,x.worker::x.saved,x.slack⟩

def active (x : Context) (s : Store) : WorkerTurn.Mem := ⟨stack x s,x.world,x.tape⟩

def back (x : Context) (s : Store) : WorkerTurn.Mem :=
  ⟨⟨{x.worker with store := s},x.input,x.saved,x.slack+1⟩,x.world,x.tape⟩

def translate (p : Schema.Program) (x : Context) (s : Store) (d : Calls.Change) :
    X (HostLive.Machine.Change emptyObs) :=
  match d.result with
  | none => .ok ⟨active x d.data.live.store,d.advice,none⟩
  | some v => HostLive.Machine.ordinary (active x s)
      (Calls.answer p (stack x s) d.data.live.store v)

variable {p : Schema.Program} {b : Raw.Budget} {x : Context} {s t : Store}
    {g f : Func} {kind : StmtKind} {d : Calls.Change} {v : Raw.Full.Value}
    {k : Raw.Spine Raw.Window}

private theorem inside [Meaning] (who : p.fns[20]? = some g)
    (quiet : ∀ dst i args ghosts, kind ≠ .Call dst i args ghosts)
    (ordinary : ∀ arg, kind ≠ .Return arg)
    (ran : Calls.perform p (alone x b s) kind = .ok d) :
    HostLive.Machine.perform p (active x s) kind = translate p x s d := by
  have op (m : Calls.State) : Calls.perform p m kind = (do
      let g ← must p.fns[m.live.fid]?
      require ((Calls.touched kind).all fun l => !m.live.views.contains l)
      let y ← Calls.inside g m.live.store kind
      return Calls.lifted m y) := by
    cases kind <;> try rfl
    · exact (quiet _ _ _ _ rfl).elim
    · exact (ordinary _ rfl).elim
  have unmarked : HostLive.Machine.marked p kind = false := by
    cases kind <;> try rfl
    exact (quiet _ _ _ _ rfl).elim
  simp only [op,alone,bindOk,mustOk,reqOk,pureOk] at ran
  obtain ⟨g',atFn,_,free,y,step,rfl⟩ := ran
  cases Option.some.inj (who.symm.trans atFn)
  have no := Goal.noResult' ordinary step
  simp only [HostLive.Machine.perform,unmarked,Bool.false_eq_true,if_false,op,active,stack,who,
    free,step,translate,Calls.lifted,no,must,require,bind,Except.bind,pure,Except.pure,if_true]
  rfl

private theorem statement [Meaning] (who : p.fns[20]? = some g)
    (quiet : ∀ dst i args ghosts, kind ≠ .Call dst i args ghosts)
    (ran : Calls.perform p (alone x b s) kind = .ok d) :
    HostLive.Machine.perform p (active x s) kind = translate p x s d := by
  by_cases ret : ∃ arg, kind = .Return arg
  · obtain ⟨arg,rfl⟩ := ret
    simp only [Calls.perform,alone,bindOk,mustOk,reqOk] at ran
    obtain ⟨g',atFn,_,free,answer⟩ := ran
    cases Option.some.inj (who.symm.trans atFn)
    cases arg with
    | none =>
      simp only [bindOk,pureOk,Calls.answer,Except.ok.injEq] at answer
      obtain ⟨_,rfl,rfl⟩ := answer
      simp only [HostLive.Machine.perform,HostLive.Machine.marked,Bool.false_eq_true,if_false,
        Calls.perform,active,stack,who,free,must,require,bind,Except.bind,pure,Except.pure,if_true]
      rfl
    | some q =>
      simp only [bindOk,mustOk,Calls.answer,Except.ok.injEq] at answer
      obtain ⟨_,got,rfl⟩ := answer
      simp only [HostLive.Machine.perform,HostLive.Machine.marked,Bool.false_eq_true,if_false,
        Calls.perform,active,stack,who,free,got,must,require,bind,Except.bind,if_true]
      rfl
  · exact inside who quiet (fun arg eq => ret ⟨arg,eq⟩) ran

theorem effect [Meaning] (who : p.fns[20]? = some g) (quiet : Goal.Quiet k)
    (ran : effectAt Raw.machine Calls.engine p f (alone x b s) k = .ok d) :
    effectAt Raw.machine (HostLive.Machine.engine emptyObs) p f (active x s) k =
      translate p x s d := by
  match k with
  | [] => contradiction
  | .block w :: rest =>
    simp only [effectAt] at ran ⊢
    cases atSite : Raw.machine.fetch w with
    | none => rw [atSite] at ran; cases ran; rfl
    | some pair =>
      obtain ⟨stmt,n⟩ := pair
      rw [atSite] at ran
      exact statement who (quiet w rest stmt n rfl atSite) ran
  | .loop _ .top _ :: _ | .loop _ .body _ :: _ => cases ran; rfl
  | .loop l .head _ :: _ =>
    simp only [effectAt,Calls.engine,Calls.branch,alone,bindOk,pureOk,reqOk] at ran
    obtain ⟨_,free,y,step,rfl⟩ := ran
    have none := Goal.noResult (f := g) (i := .If l.cond [] []) (by simp) step
    simp only [effectAt,HostLive.Machine.engine,Calls.branch,active,stack,free,step,translate,
      none,require,bind,Except.bind,pure,Except.pure,if_true]
    rfl

theorem answer {before : Store} (who : p.fns[20]? = some g)
    (finished : Calls.finish p (alone x b s) v = true)
    (empty : s.retired = []) (resume : Calls.resume x.worker (some 22) [] v = some t) :
    Calls.answer p (stack x before) s v = .ok {data := (back x t).calls} := by
  simp only [Calls.finish,alone,who,List.isEmpty_nil,List.map_nil,List.append_nil,List.all_nil,
    Bool.and_true,Bool.true_and] at finished
  simp only [Calls.answer,stack,who,Calls.collect,bindOk,mustOk,reqOk,pureOk,Prod.exists]
  exact ⟨g,rfl,[],s,rfl,(),finished,_,resume,by simp [back,empty]⟩

#print axioms effect
#print axioms answer
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Scan.Nested
