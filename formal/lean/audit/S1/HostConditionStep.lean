import HostConditions

/-! Reduce one instruction to its data, control and continuation
    conditions. A completed host call supplies a new world and tail.
    An ordinary transition keeps both. -/
namespace Makoto.S1.HostLive.Machine.VC
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

variable {C : Type} {obs : Obs} {p : Schema.Program} {f g : Func} {k : StmtKind}
  {m : Calls.State} {a : Site} {w u : Effects.World} {b : Raw.Budget} {n : Nat}
  {cur : Raw.Cursor C} {c : Raw.Config C} {Q : Machine.Goal C} {limit : Bool}

def suffix (cur : Raw.Cursor C) (p : Schema.Program) (f : Func) (b : Raw.Budget)
    (limit : Bool) (Q : Machine.Goal C) (n : Nat) (rs : Tape obs) : Continue C :=
  fun c m w => accept limit Q (drive cur (engine obs) p f b n c ⟨m,w,rs⟩)

private theorem before (d : Machine.Change obs) (r : Result C obs) :
    accept limit Q (r.before d) ↔ accept limit Q r := by cases r <;> rfl

theorem single {rs tail : Tape obs} {act : X Calls.Change}
    (room : spent cur b c = false)
    (did : effectAt cur (engine obs) p f ⟨m,w,rs⟩ c.live.stack =
      ordinary ⟨m,u,tail⟩ act) :
    accept limit Q (drive cur (engine obs) p f b (n+1) c ⟨m,w,rs⟩) ↔
      follow cur p b limit Q (suffix cur p f b limit Q n tail) c u act := by
  rw [drive]
  simp only [room,Bool.false_eq_true,ite_false,did]
  cases act with
  | error => rfl
  | ok d =>
    cases shape : Calls.shape p d.data with
    | false =>
      simp [ordinary,engine,shape,accept,follow]
    | true =>
      have valid : (engine obs).shape p f ⟨d.data,u,tail⟩ = true := shape
      simp only [ordinary,valid,ite_true,follow,shape,true_and]
      cases st : (Raw.step cur p b d.advice c).status <;> cases ret : d.result <;>
        simp [engine,accept,suffix]
      all_goals try exact before _ _
      rename_i v
      cases final : Calls.finish p d.data v <;> simp

theorem combine {act : X Calls.Change} :
    (∀ rs : Tape obs, follow cur p b limit Q (suffix cur p f b limit Q n rs) c w act) ↔
      follow cur p b limit Q (all cur p f obs b limit Q n) c w act := by
  obtain ⟨rs⟩ := possible obs
  cases act with
  | error =>
    exact ⟨fun h => h rs,fun h _ => h⟩
  | ok d =>
    simp only [follow]
    letI : Nonempty (Tape obs) := ⟨rs⟩
    cases st : (Raw.step cur p b d.advice c).status <;> cases ret : d.result <;>
      simp [all,suffix,forall_and]

end Makoto.S1.HostLive.Machine.VC
