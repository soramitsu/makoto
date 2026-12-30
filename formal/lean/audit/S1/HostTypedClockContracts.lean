import HostTypedClockEntry
import HostTypedMixedRows

/-! A completed source contract predicts both scheduler outcomes.
    If resources are insufficient neither cursor can invent a return. -/
namespace Makoto.S1.Cooperative.Network.Typed.Clock
open Schema HostLive Raw.Full Raw.Full.Goal
open HostReserve.VC (actual)
open HostReserve.VC.Bound (threshold)
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {bs : List UInt8} {ids : List Nat}
    {f : Func} {obs : Machine.Obs} {a : HostBox.Request obs}

def Returned [Meaning] (bs : List UInt8) (p : Schema.Program)
    (a : HostBox.Request obs) (f : Func) : Prop :=
  ∃ out, HostReserve.enter p a = .success out ∧ HostReserve.entry bs a = .success out ∧
    Promises p f a.args out.memory.host.calls.live.store out.value ∧ Predicted p a out

theorem finished [Meaning] (ok : Mixed.Completed (@Carried) bs p a f) :
    Returned bs p a f := by
  obtain ⟨out,_,run,entry,seen,_,post⟩ := ok
  exact ⟨out,run,entry,post,predicted run seen⟩

def Limited (bs : List UInt8) (p : Schema.Program) (a : HostBox.Request obs) :=
  Mixed.Refused bs p a ∧ ∀ codes seed,
    launch Raw.machine p a codes seed = none ∧ launch Raw.source p a codes seed = none

theorem limited (no : Mixed.Refused bs p a) : Limited bs p a := by
  refine ⟨no,?_⟩
  obtain ⟨site,ticks,_,bad,_⟩ := no
  intro codes seed
  constructor
  · cases result : launch Raw.machine p a codes seed with
    | none => rfl
    | some log =>
      obtain ⟨out,run,_⟩ := launchIff.mp result
      rw [bad] at run
      contradiction
  · unfold launch
    unfold HostReserve.enter at bad
    rw [← Raw.initial Raw.machine]
    split at bad
    · rename_i zero; simp [zero]
    rename_i depth
    rw [if_neg depth]
    cases idx : p.fns[a.fid]? with
    | none => rfl
    | some f =>
      cases hit : Raw.beginAt Raw.machine p a.fid with
      | none => rfl
      | some q =>
        simp only [idx,hit] at bad
        simp only [Option.map_some]
        cases init : Calls.prepare p f a.args with
        | none => rfl
        | some m =>
          simp only [init] at bad
          have sourceRun : Raw.Full.drive Raw.source (HostReserve.engine obs a.oracle) p f
              a.budget a.fuel (Raw.erase Raw.machine q) (HostBox.start a f m) =
              .rejected .limit site ticks := by
            rw [← Raw.Full.simulates,bad]
            rfl
          have atSource : Raw.beginAt Raw.source p a.fid = some (Raw.erase Raw.machine q) := by
            rw [← Raw.initial Raw.machine,hit]
            rfl
          rw [Typed.start seed atSource]
          exact rejected (allocating obs a.oracle) (t := {}) sourceRun

/-- Every body outside the task set has either a checked prediction or
    a typed resource refusal. The bounds for total functions are uniform
    in the scheduler, host replies and allocation oracle. -/
def Runs (bs : List UInt8) (p : Schema.Program) (ids : List Nat) :=
  (∀ q, Raw.Represents bs q ↔ q = p) ∧ (∃ m, Goal.Follows p m) ∧
  ∀ m, Goal.Follows p m → ∀ next i, i ∉ ids → ∀ (f : Func) (code : Raw.Block),
    p.fns[i]? = some f → f.body = some code →
    ∀ args, Static.Admissible p f args → @Requires m p f args → ∀ input,
      (∀ (b : Raw.Budget) (obs : Machine.Obs) w fuel oracle (tape : Machine.Tape obs),
        let a := actual ⟨i,args,b,fuel,next,w,input⟩ oracle tape
        @Returned obs m bs p a f ∨ Limited bs p a) ∧
      (f.mayDiverge = false → ∃ d s, ∀ b : Raw.Budget,
        d ≤ b.depth → s ≤ b.steps → ∀ (obs : Machine.Obs) w fuel, threshold b ≤ fuel →
        ∀ oracle (tape : Machine.Tape obs),
          @Returned obs m bs p (actual ⟨i,args,b,fuel,next,w,input⟩ oracle tape) f)

theorem checkedRuns (ok : Mixed.Outside (@Carried) bs p ids) : Runs bs p ids := by
  refine ⟨ok.1,ok.2.1,?_⟩
  intro m eqs next i free f code index body args good pre input
  letI : Meaning := m
  obtain ⟨safe,total⟩ := ok.2.2 m eqs next i free f code index body args good pre input
  constructor
  · intro b obs w fuel oracle tape
    exact (safe b obs w fuel oracle tape).imp finished limited
  intro must
  obtain ⟨d,s,all⟩ := total must
  exact ⟨d,s,fun b deep long obs w fuel room oracle tape =>
    finished (all b deep long obs w fuel room oracle tape)⟩

#print axioms finished
#print axioms limited
#print axioms checkedRuns
end Makoto.S1.Cooperative.Network.Typed.Clock
