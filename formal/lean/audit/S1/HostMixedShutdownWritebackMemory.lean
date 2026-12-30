import HostMixedShutdownWritebackLogged

/-! Shift owns its argument only for the duration of the call.
    Align the private argument store with the borrowed worker array.
    The machine returns it to worker slot 4 through Calls.answer. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send.Slide
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open WorkerTurn (Mem Config)
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

structure Context where
  caller : Raw.Frame Raw.Window
  below : EchoStart.Saved
  offset : Nat
  calls : Calls.State
  worker : Store
  width : Nat
  io : Worker.IOState emptyObs

def alone (x : Context) (b : Raw.Budget) (s : Store) : Calls.State :=
  ⟨⟨6,s,[],[(0,some ⟨0,[]⟩)],none⟩,x.calls.input,[],b.depth-1⟩

def stack (x : Context) (s : Store) : Calls.State :=
  EchoWriteback.child x.calls x.worker x.width s

def active (x : Context) (s : Store) : Mem := ⟨stack x s,x.io.world,x.io.tape⟩

def back (x : Context) (calls : Calls.State) : Mem :=
  ⟨calls,x.io.world,x.io.tape⟩

def translate (p : Schema.Program) (x : Context) (s : Store) (d : Calls.Change) :
    X (HostLive.Machine.Change emptyObs) :=
  match d.result with
  | none => .ok ⟨active x d.data.live.store,d.advice,none⟩
  | some v => HostLive.Machine.ordinary (active x s)
      (Calls.answer p (stack x s) d.data.live.store v)

open Worker (IOState)
open Raw.EchoBudget.Guards (Watch Bound Caller sampled)
open Raw (erase machine)
variable {p : Schema.Program} {g f shift : Func} {worker b : Raw.Budget}
    {x : Context} {c d e : Config} {m u v : Mem} {s t : Store} {a : Raw.Advice}
    {first view next : Watch} {initial : Config} {before : Mem} {answer : Calls.State}
variable {kind : StmtKind} {change : Calls.Change} {k : Raw.Spine Raw.Window}

private theorem inside [Meaning] (who : p.fns[6]? = some g)
    (quiet : ∀ dst i args ghosts, kind ≠ .Call dst i args ghosts)
    (ordinary : ∀ arg, kind ≠ .Return arg)
    (ran : Calls.perform p (alone x b s) kind = .ok change) :
    HostLive.Machine.perform p (active x s) kind = translate p x s change := by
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
  simp only [HostLive.Machine.perform,unmarked,Bool.false_eq_true,if_false,op,active,stack,EchoWriteback.child,who,
    free,step,translate,Calls.lifted,no,must,require,bind,Except.bind,pure,Except.pure,if_true]
  rfl

private theorem statement [Meaning] (who : p.fns[6]? = some g)
    (quiet : ∀ dst i args ghosts, kind ≠ .Call dst i args ghosts)
    (ran : Calls.perform p (alone x b s) kind = .ok change) :
    HostLive.Machine.perform p (active x s) kind = translate p x s change := by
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
        Calls.perform,active,stack,EchoWriteback.child,who,free,must,require,bind,Except.bind,pure,Except.pure,if_true]
      rfl
    | some q =>
      simp only [bindOk,mustOk,Calls.answer,Except.ok.injEq] at answer
      obtain ⟨_,got,rfl⟩ := answer
      simp only [HostLive.Machine.perform,HostLive.Machine.marked,Bool.false_eq_true,if_false,
        Calls.perform,active,stack,EchoWriteback.child,who,free,got,must,require,bind,Except.bind,if_true]
      rfl
  · exact inside who quiet (fun arg eq => ret ⟨arg,eq⟩) ran

theorem effect [Meaning] (who : p.fns[6]? = some g) (quiet : Goal.Quiet k)
    (ran : effectAt Raw.machine Calls.engine p f (alone x b s) k = .ok change) :
    effectAt Raw.machine (HostLive.Machine.engine emptyObs) p f (active x s) k =
      translate p x s change := by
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
    simp only [effectAt,HostLive.Machine.engine,Calls.branch,active,stack,EchoWriteback.child,free,step,translate,
      none,require,bind,Except.bind,pure,Except.pure,if_true]
    rfl

#print axioms effect
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send.Slide
