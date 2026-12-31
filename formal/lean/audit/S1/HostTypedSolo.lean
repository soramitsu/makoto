import CooperativeCore

/-! Ordinary instructions need no task effects. For a single entry task the
    network supplies exactly the local advice when no switch is requested.
    The running and return cases preserve the complete scheduler state
    apart from the new step count, control stack and terminal result. -/
namespace Makoto.S1.Cooperative.Network.Typed
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4100000

variable {C V : Type} {cur : Raw.Cursor C} {p : Program} {b : Raw.Budget}
    {cfg : Raw.Config C} {a : Raw.Advice} {e : Raw.Event C} {fid : Nat}

def encode (v : V) (a : Raw.Advice) : Answer V :=
  ⟨a,false,0,v,v,fun x _ => x⟩

def solo (seed : Seed) (cfg : Raw.Config C) : System C V :=
  ⟨{seed,spent := cfg.ticks},fun i => if i = 1 then some cfg else none⟩

def final (seed : Seed) (v : V) (ticks : Nat) : System C V :=
  ⟨{seed,spent := ticks,stop := .returned v},fun _ => none⟩

theorem start (seed : Seed) (hit : Raw.beginAt cur p fid = some cfg) :
    (Network.initial cur p fid seed : System C V) = solo seed cfg := by
  have zero : cfg.ticks = 0 := by
    simp only [Raw.beginAt,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at hit
    obtain ⟨_,_,_,_,rfl⟩ := hit
    rfl
  simp only [Network.initial,solo,hit,zero]

variable [DecidableEq V]

private theorem commits (codes : Codes V) (seed : Seed) (v : V)
    (cmd : command cur p cfg = .ordinary)
    (alone : a.moreTasks = false) (quiet : a.switches = false)
    (step : Raw.step cur p b a cfg = e) :
    tick cur p b codes (solo seed cfg) (encode v a) =
      commit cur p codes (solo seed cfg) (encode v a) .ordinary e := by
  have same : advise (solo seed cfg).pool (encode v a) .ordinary = a := by
    change {a with moreTasks := false,switches := false} = a
    cases a
    simp only at alone quiet
    rw [alone,quiet]
  change commit cur p codes (solo seed cfg) (encode v a) (command cur p cfg)
    (Raw.step cur p b (advise (solo seed cfg).pool (encode v a) (command cur p cfg)) cfg) = _
  rw [cmd,same,step]

theorem running (codes : Codes V) (seed : Seed) (v : V)
    (cmd : command cur p cfg = .ordinary)
    (alone : a.moreTasks = false) (quiet : a.switches = false)
    (step : Raw.step cur p b a cfg = e) (status : e.status = .running) :
    tick cur p b codes (solo seed cfg) (encode v a) = solo seed e.state := by
  rw [commits codes seed v cmd alone quiet step]
  simp only [commit,status]
  refine congrArg (System.mk _) ?_
  funext i
  by_cases h : i = 1 <;> simp [solo,stacks,status,h]

theorem returned (codes : Codes V) (seed : Seed) (v : V)
    (cmd : command cur p cfg = .ordinary)
    (alone : a.moreTasks = false) (quiet : a.switches = false)
    (step : Raw.step cur p b a cfg = e) (status : e.status = .returned) :
    tick cur p b codes (solo seed cfg) (encode v a) = final seed v e.state.ticks := by
  rw [commits codes seed v cmd alone quiet step]
  simp only [commit,status]
  refine congrArg (System.mk _) ?_
  funext i
  simp [solo,stacks,status]

#print axioms start
#print axioms running
#print axioms returned
end Makoto.S1.Cooperative.Network.Typed
