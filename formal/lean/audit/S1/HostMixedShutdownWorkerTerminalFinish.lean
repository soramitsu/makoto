import HostMixedShutdownWorkerTerminalNotice

/-! Check the caller's return and the handle release once, using
    the original store. The two exits then hold at every old word. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Terminal
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

open WorkerTurn (Mem Config)
variable {p : Schema.Program} {b : Raw.Budget} {e : Continuous.Counter}
    {g : Func} {code : Raw.Block} {sp : Nat → Span} {old y : Int}
    {s : Store} {m : Mutex.Machine}

def ending (p : Schema.Program) (b : Raw.Budget) (e : Continuous.Counter)
    (g : Func) (code : Raw.Block) (n : Nat) : Option Config := do
  let slots ← WorkerTurn.release g e.before.aux
  guard ((slots 1).isNone && (slots 2).isNone)
  let (c,u) ← run p g b 1 (atPC e code 12 (e.after.ticks+5+n)) (state e)
  let z ← Continuous.exit p g b c u
  guard (z.ticks == e.after.ticks+7+n)
  return z

variable {z : Config} {n : Nat}

theorem endingFields (ok : ending p b e g code n = some z) :
    ∃ slots c u, WorkerTurn.release g e.before.aux = some slots ∧
    (slots 1).isNone = true ∧ (slots 2).isNone = true ∧
    run p g b 1 (atPC e code 12 (e.after.ticks+5+n)) (state e) = some (c,u) ∧
    Continuous.exit p g b c u = some z ∧ z.ticks = e.after.ticks+7+n := by
  simp only [ending,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
    Calls.guarded,Bool.and_eq_true,beq_iff_eq,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨slots,release,_,⟨one,two⟩,c,u,pop,_,done,_,ticks,rfl⟩ := ok
  exact ⟨slots,c,u,release,one,two,pop,done,ticks⟩

theorem Ready.quiet (r : Ready p b e g code sp 0) (valid : Raw.Data.inRange .U64 old = true)
    (ok : ending p b e g code 0 = some z) :
    endAt p b (resumed e old) = some z := by
  obtain ⟨slots,c,u,erased,_,_,pop,done,ticks⟩ := endingFields ok
  have cleared : run p g b 4 (resumed e old).ctrl (resumed e old).data.host =
      some (atPC e code 10 (e.after.ticks+3),put e (tested e old 0)) :=
    Duration.SharedEntry.runMore (r.choice valid) (r.clear valid false)
  have room : e.after.ticks+7 ≤ b.steps := r.room
  have pair := r.drops (e.after.ticks+3) (by omega)
  have back := r.returns valid (e.after.ticks+5)
  have fid : (resumed e old).ctrl.live.fid = 7 := r.first.1
  have site : place Raw.machine (resumed e old).ctrl.live.stack = 53 := r.first.2
  have owner : (store (resumed e old)).locals[3]? = some (number 0 .U64) := (r.parent old).1
  have stamp : (resumed e old).ctrl.ticks = e.after.ticks := rfl
  change WorkerTurn.release g (resumed e old).aux = _ at erased
  change z.ticks = e.after.ticks+7 at ticks
  simp only [endAt,fid,site,owner,r.accepts,r.caller.fn,Option.bind_eq_bind,Option.bind_some,
    cleared,erased,Bool.and_self,guard,ite_true,pure,pair,back,pop,done,ticks,stamp,
    beq_self_eq_true,decide_eq_true room]

theorem Ready.signal (r : Ready p b e g code sp 1) (valid : Raw.Data.inRange .U64 old = true)
    (ok : ending p b e g code 1 = some z) :
    Signal.finish p b (resumed e old) = some z := by
  obtain ⟨slots,c,u,erased,one,two,pop,done,ticks⟩ := endingFields ok
  have room : e.after.ticks+8 ≤ b.steps := r.room
  have cleared : run p g b 1 (next e code sp) (put e (tested e old 1)) =
      some (atPC e code 10 (e.after.ticks+4),put e (tested e old 1)) := r.clear valid true
  have pair := r.drops (e.after.ticks+4) (by omega)
  have back := r.returns valid (e.after.ticks+6)
  have stamp : (next e code sp).ticks = e.after.ticks+4 := rfl
  change WorkerTurn.release g (resumed e old).aux = _ at erased
  change z.ticks = e.after.ticks+8 at ticks
  simp only [Signal.finish,r.post valid,Signal.retire,r.caller.fn,Option.bind_eq_bind,
    Option.bind_some,cleared,erased,one,two,Bool.and_self,guard,ite_true,pure,pair,
    back,pop,done,ticks,stamp,beq_self_eq_true,decide_eq_true room]

theorem Ready.dispatch (r : Ready p b e g code sp y)
    (ok : ending p b e g code (decide (y ≠ 0)).toNat = some z)
    (law : Duration.ListenerRules p b m) (valid : Raw.Data.inRange .U64 old = true) :
    (y = 0 → m.dispatch (resumed e old) = .ret Raw.Full.unit) ∧
    (y = 1 → m.dispatch (resumed e old) = .fault .invalid ∧
      (Signal.finish p b (resumed e old)).isSome = true) := by
  rw [r.action law]
  constructor
  · rintro rfl
    rw [r.quiet valid ok]
    rfl
  rintro rfl
  refine ⟨?_,by rw [r.signal valid ok];rfl⟩
  have owner : (store (resumed e old)).locals[3]? = some (number 1 .U64) := (r.parent old).1
  simp only [endAt,r.caller.fn,Option.bind_eq_bind,Option.bind_some,owner,
    show (some (number 1 .U64) == some (number 0 .U64)) = false by decide,Bool.and_false]
  rfl

#print axioms endingFields
#print axioms Ready.quiet
#print axioms Ready.signal
#print axioms Ready.dispatch

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Terminal
