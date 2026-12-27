import EchoExitSite
import EchoExitReturn

/-! A worker after its lock either continues with site 5, or closes with
    the next tape reply. Combine the two discriminants with the loaded
    continuation and with the caller's outstanding stack and clock. -/
namespace Makoto.S1.HostLive.EchoExit
open Schema Raw Full Goal EchoLockStep
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6144

def after (z : Config Window) (x : Point) (stopped : Bool) (rounds : Nat) :=
  advance z x stopped (more rounds)
def plan (stopped : Bool) (rounds : Nat) := choices stopped (more rounds)

structure Routed (p : Schema.Program) (f : Func) (x : Point) (c : Span)
    (z : Config Window) (m : Calls.State) (s : Store) (socket parent : Int)
    (rounds : Nat) (stopped : Bool) (w : Effects.World) {obs : Machine.Obs}
    (rs : Machine.Tape obs) (budget : Raw.Budget) : Prop where
  locals : Ran p x c m s w rs rounds stopped
  raw : Raw.run machine p budget z (plan stopped rounds) =
    (.running,after z x stopped rounds)
  ready : Ready p f (updated s stopped rounds) socket parent rounds stopped
  kept : ∀ i, 7 ≠ i → (updated s stopped rounds).locals[i]? = s.locals[i]?
  restart : again stopped rounds = true →
    (after z x stopped rounds).live.stack = .block (machine.start x.loop.body) :: x.tail ∧
      (updated s stopped rounds).locals[7]? = some (bit true) ∧
      stopped = false ∧ rounds < 1000000 ∧ ∃ loc, x.loop.body[0]? = some ⟨increment,5,loc⟩
  leaving : again stopped rounds = false →
    (after z x stopped rounds).live.stack = [.block ⟨x.body,4⟩] ∧
      EchoClose.Start p f (updated s stopped rounds) socket parent

variable {p : Schema.Program} {f : Func} {x : Point} {stmt : Stmt}
  {a b c : Span} {sp : Nat → Span} {atomic : EchoCounter.Site → Stmt}
  {s : Store} {m : Calls.State} {socket parent : Int} {rounds : Nat} {stopped : Bool}
  {w : Effects.World} {obs : Machine.Obs} {rs : Machine.Tape obs}
  {z : Config Window} {budget : Raw.Budget}

theorem Link.route (link : Link p f x stmt a b c sp atomic)
    (pc : z.live.stack = afterLock x) (fid : m.live.fid = 7) (views : m.live.views = [])
    (ready : Ready p f s socket parent rounds stopped) (w : Effects.World) (rs : Machine.Tape obs)
    (within : z.ticks + cost stopped ≤ budget.steps) :
    Routed p f x c z m s socket parent rounds stopped w rs budget := by
  have stable := ready.after link.bitType
  refine ⟨runs link.shape (f := f) ⟨link.lock.fn,fid,views,link.receive⟩ ready w rs,
    control link.shape pc p stopped (more rounds) within,stable,preserves s stopped rounds,?_,?_⟩
  · intro yes
    have cond := yes
    simp only [again,more,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at cond
    refine ⟨?_,?_,cond.1,cond.2,link.beginAt⟩
    · unfold again at yes; simp [after,advance,destination,yes]
    · simp only [updated,cond.1,Bool.false_eq_true,if_false,more,decide_eq_true cond.2]
      exact EchoReceive.putAt ready.toFree (by decide) _
  · intro no
    unfold again at no
    exact ⟨by simp [after,advance,destination,no],stable.start link.close.shape⟩

structure Closed (p : Schema.Program) (f : Func) (z : Config Window) (m : Calls.State)
    (s : Store) (socket parent : Int) (rounds : Nat) (stopped : Bool)
    (w : Effects.World) {obs : Machine.Obs} (rs : Machine.Tape obs) (budget : Raw.Budget) : Prop where
  path : exits z (cost stopped + EchoClose.cost (wake parent))
    (Raw.run machine p budget z (plan stopped rounds ++ EchoClose.choicesFor (wake parent)))
  net : let r := (rs 0 (EchoClose.net socket)).val
    Machine.perform p ⟨Machine.put m (updated s stopped rounds),w,rs⟩ EchoClose.close =
      .ok {data := ⟨Machine.put m (EchoClose.closed (updated s stopped rounds) r.status),
        EchoClose.charged w,Machine.tail rs⟩}
  returned : ∀ old, Data.inRange .U64 old = true →
    let r := (rs 0 (EchoClose.net socket)).val
    EchoClose.Done p f (updated s stopped rounds) w obs r parent old ∧
      Calls.finish p (Calls.boot f 7 (EchoClose.last (updated s stopped rounds) r.status old parent)
        budget m.input) Full.unit = true

theorem Link.finish (link : Link p f x stmt a b c sp atomic)
    (routed : Routed p f x c z m s socket parent rounds stopped w rs budget)
    (leave : again stopped rounds = false) (fid : m.live.fid = 7) (views : m.live.views = [])
    (root : z.live.fid = 7) (ordinary : z.live.unlock = false)
    (within : z.ticks + cost stopped + EchoClose.cost (wake parent) ≤ budget.steps)
    (depth : z.saved.length ≤ budget.depth) :
    Closed p f z m s socket parent rounds stopped w rs budget := by
  obtain ⟨position,start⟩ := routed.leaving leave
  refine ⟨?_,link.closeStep fid views start w rs,?_⟩
  · have out := finishPath (x := x) link.close.control
      (z := after z x stopped rounds) root ordinary position rfl parent within depth
    rw [Raw.splice,routed.raw]
    simp only [continuing,if_true]
    refine ⟨out.1.trans (Nat.add_assoc _ _ _),out.2⟩
  · intro old fits reply
    exact ⟨EchoClose.steps link.close.shape start (rs 0 (EchoClose.net socket)).property fits,
      link.close.finished routed.ready.owners reply.status old parent budget m.input⟩

#print axioms Link.route
#print axioms Link.finish
end Makoto.S1.HostLive.EchoExit
