import HostMixedShutdownShiftTransitions
import HostMixedShutdownShiftAdmin

/-! Every recorded shift state has the slot information required at
    its current command. The state before the first command only needs
    the checked count and the real saved caller. -/
namespace Makoto.S1.Raw.EchoBudget.Guards.ShiftLoop
open Schema Raw.Full Raw.Full.Goal
open HostLive.StaticFlow.CellStep
open Mutex.Accept
open WorkerTurn (Mem)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {g f : Func} {x y z : Tag}
    {s t : Store} {m u : Mem} {a : Advice} {b : Budget}
    {k i j n len : Nat} {sp : Span} {d e : Full.Change}
    {h r : Watch} {c v : Config Block} {xs ys body : Raw.Block}
    {tail : Spine Block} {l : Loop}



open Continuous.Duration.SharedEntry.Walk.Send.Slide (Logged)

theorem preserve (move : Event p g b c m h a v u r) (atStart : At p f c m h) :
    Future p f v u r := by
  obtain ⟨slot,lower,x,shape,facts⟩ := atStart
  generalize eq : c.live.stack = k at shape
  cases shape with
  | done =>
    have impossible := move.hit
    rw [eq] at impossible
    contradiction
  | next flow rest =>
    cases flow with
    | nil => exact pop move slot lower eq rest facts
    | next flat rule remain =>
      exact linearStep move slot lower eq flat rule (.next remain rest) facts
    | loop test iter remain =>
      exact push move slot lower eq test iter (.next remain rest) facts
    | ret => exact ret move lower eq
  | top ok rest => exact beginHead move slot lower eq ok rest facts
  | head ok rest => exact head move slot lower eq ok rest facts
  | body ok rest => exact again move slot lower eq ok rest facts

theorem invariant {first last : Config Window} {w : Mem} {initial : Watch}
    (prior : At p f (erase machine first) w initial)
    (past : Logged p g b first w initial last m h)
    (actor : last.live.fid = 6) : At p f (erase machine last) m h := by
  induction past with
  | begin => exact prior
  | extend _ old hit go same seen ih =>
    exact preserve (event old hit go same seen) (ih old) actor

#print axioms preserve
#print axioms invariant

open Continuous.Duration.SharedEntry.Walk
variable {saved : List (Raw.Frame Window)} {code : Raw.Block}

theorem original (ok : valid p = true) (slot : p.fns[6]? = some f)
    (fn : f.body = some code) (actor : m.calls.live.fid = 6)
    (lower : ∃ prior tail, saved = prior :: tail ∧ prior.fid = 7)
    (inside : k ≤ n) (cap : n ≤ 4096)
    (one : m.calls.live.store.locals[1]? = some (number k .Usize))
    (two : m.calls.live.store.locals[2]? = some (number n .Usize)) :
    At p f (erase machine (⟨Raw.start machine 6 code,saved,j⟩ : Config Window)) m h := by
  simp only [valid,slot,Option.any_some,fn] at ok
  refine ⟨by rw [actor]; exact slot,?_,.start,?_,.start one two inside cap⟩
  · obtain ⟨prior,tail,rfl,lower⟩ := lower
    exact ⟨eraseFrame machine prior,_,rfl,lower⟩
  simp only [erase,eraseStart]
  exact .next (flow ok) .done

theorem checked (actor : c.live.fid = 6) (atState : At p f c m h) :
    ∃ r, h.check p c m.calls.live.store a = some r := by
  obtain ⟨_,_,phase,shape,facts⟩ := atState
  unfold Watch.check
  generalize eq : c.live.stack = stack at shape ⊢
  cases shape with
  | done | top | body => exact ⟨_,rfl⟩
  | @next x y xs tail code rest =>
    cases xs with
    | nil => exact ⟨_,rfl⟩
    | cons stmt more => simp only; split <;> exact ⟨_,rfl⟩
  | head good rest =>
    obtain ⟨n,len,prev,more,_,top,step,read⟩ := observed facts
    cases yes : a.condition
    · exact ⟨_,rfl⟩
    simp [actor,good.site,good.flag,top,read,step,guard]

theorem samples (ok : valid p = true) (slot : p.fns[6]? = some f)
    (fn : f.body = some code) (actor : m.calls.live.fid = 6)
    (lower : ∃ prior tail, saved = prior :: tail ∧ prior.fid = 7)
    (inside : k ≤ n) (cap : n ≤ 4096)
    (one : m.calls.live.store.locals[1]? = some (number k .Usize))
    (two : m.calls.live.store.locals[2]? = some (number n .Usize)) :
    Send.Slide.Samples p g b (⟨Raw.start machine 6 code,saved,j⟩ : Config Window) m h := by
  intro c u view past who v a _
  exact checked who (invariant (original ok slot fn actor lower inside cap one two) past who)

theorem quiet (ok : valid p = true) (slot : p.fns[6]? = some f)
    (fn : f.body = some code) (actor : m.calls.live.fid = 6)
    (lower : ∃ prior tail, saved = prior :: tail ∧ prior.fid = 7)
    (inside : k ≤ n) (cap : n ≤ 4096)
    (one : m.calls.live.store.locals[1]? = some (number k .Usize))
    (two : m.calls.live.store.locals[2]? = some (number n .Usize)) :
    ∀ {c u view}, Send.Slide.Logged p g b
      (⟨Raw.start machine 6 code,saved,j⟩ : Config Window) m h c u view →
      c.live.fid = 6 → Full.Goal.Quiet c.live.stack := by
  intro c u view past who w r stmt next stack fetched dst id args ghosts call
  obtain ⟨_,_,x,shape,_⟩ := invariant (original ok slot fn actor lower inside cap one two) past who
  have step := machine.current w
  rw [fetched] at step
  have front : machine.rest w = stmt :: machine.rest next := by
    cases eq : machine.rest w <;> rw [eq] at step <;> cases step
    rfl
  rcases stmt with ⟨op,site,loc⟩
  change op = _ at call
  subst op
  simp only [erase,eraseFrame,stack,List.map_cons,eraseCont,front] at shape
  cases shape with
  | next flow _ =>
    cases flow with
    | next plain _ _ => contradiction

#print axioms original
#print axioms checked
#print axioms samples
#print axioms quiet
end Makoto.S1.Raw.EchoBudget.Guards.ShiftLoop
