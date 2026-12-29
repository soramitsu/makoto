import HostMixedSoloChecked

/-! Discard a bounded deterministic prefix. An unsupported action
    or exhausted scan leaves the current task table to be proved. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Alone
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC (actual)
variable {o : Heap.Oracle} {req : HostBox.Request obs} {q : Node obs}
    {f : Schema.Func} {c : Raw.Config Raw.Window} {t : Store}
variable {m : Driver obs} {r u : Pool obs} {v : Node obs} {z : PoolState obs}

inductive Leaves (obs : Machine.Obs) where
  | blocked
  | one (x : PoolState obs)
  | fork (deny grant : Pool obs)

def Duties (m : Driver obs) : Leaves obs → Prop
  | .blocked => False
  | .one x => Safe m x
  | .fork deny grant => Safe m (.running deny) ∧ Safe m (.running grant)

def run (m : Driver obs) : Nat → Pool obs → Node obs → Leaves obs
  | 0,r,_ => .one (.running r)
  | n+1,r,q =>
    match move m r (m.dispatch q) with
    | .again u v => run m n u v
    | .blocked => .blocked
    | .done z => .one z
    | .fork deny grant => .fork deny grant
    | .wait => .one (.running r)

theorem still (s : Only r q) (act : Action obs) (again : move m r act = .again u v) :
    Only u v := by
  have same : ∀ u : Pool obs, u.tasks = (r.resume 1 10 v).tasks → Only u v := by
    intro t eq
    unfold Only
    rw [eq]
    exact s.resume _
  apply same
  cases act <;> simp only [move] at again <;> try contradiction
  all_goals try split at again <;> try contradiction
  all_goals cases again <;> rfl

theorem reduce (s : Only r q) (n : Nat) :
    Safe m (.running r) ↔ Duties m (run m n r q) := by
  induction n generalizing r q with
  | zero => rfl
  | succ n ih =>
    rw [accepted s,run]
    cases step : move m r (m.dispatch q) with
    | again u v =>
      have only := still s _ step
      rw [Acceptable,and_iff_right only]
      exact ih only
    | _ => rfl

def start (m : Driver obs) (q : Node obs) (n : Nat) :=
  run m n (freshTable q) q

theorem entry (id : req.fid = 10) (rest : Driver obs) (n : Nat) :
    let m := machine p req.budget req.oracle rest
    Runtime p req rest (.handoff q) ↔ Duties m (start m q n) := by
  dsimp only [Runtime]
  rw [id]
  exact reduce (alone q) n

theorem impossible (id : req.fid = 10) {rest : Driver obs}
    (hits : start (machine p req.budget req.oracle rest) q n = .blocked) :
    ¬ Runtime p req rest (.handoff q) := by
  intro h
  have no := (entry id rest n).mp h
  rw [hits] at no
  exact no


#print axioms still
#print axioms reduce
#print axioms entry
#print axioms impossible
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Alone
