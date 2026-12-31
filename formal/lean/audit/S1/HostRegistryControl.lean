import HostRegistryScan

/-! The scan follows the real control stack, including suspended
    callers and the loop target selected by a nonlocal jump. -/
namespace Makoto.S1.Cooperative.Network.Registry
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 8192

variable {V : Type} {s : Pool V} {P Q : Nat → Prop} {c : Codes V}
open Schema
variable {p : Program} {C : Type} {cur : Raw.Cursor C} {cfg : Raw.Config C}
    {k : Raw.Spine C} {l : Raw.Loop} {b : Raw.Budget} {a : Raw.Advice}

def UnitOk (cur : Raw.Cursor C) (p : Program) : Raw.Cont C → Prop
  | .block pc => Clear p (cur.rest pc)
  | .loop loop .. => Clear p loop.head ∧ Clear p loop.body

def Safe (cur : Raw.Cursor C) (p : Program) (k : Raw.Spine C) :=
  ∀ u ∈ k, UnitOk cur p u

def Control (cur : Raw.Cursor C) (p : Program) (cfg : Raw.Config C) :=
  Safe cur p cfg.live.stack ∧ ∀ frame ∈ cfg.saved, Safe cur p frame.stack

theorem push {u : Raw.Cont C} : Safe cur p (u :: k) ↔ UnitOk cur p u ∧ Safe cur p k :=
  List.forall_mem_cons

theorem jump {leave : Bool} {d : Nat} {out : Raw.Spine C}
    (ok : Safe cur p k) (hit : Raw.unwind leave d k = .ok out) : Safe cur p out := by
  obtain ⟨before,l,q,first,after,rfl,_,_,rfl⟩ := Raw.target hit
  have tail : Safe cur p (.loop l q first :: after) :=
    fun u mem => ok u (List.mem_append_right before mem)
  split
  · exact (push.mp tail).2
  · obtain ⟨frame,more⟩ := push.mp tail
    exact push.mpr ⟨frame,more⟩

theorem fresh {code : Raw.Block} {id : Nat} {lock : Bool}
    (ok : Clear p code) : Safe cur p (Raw.start cur id code lock).stack := by
  simp [Raw.start,Safe,UnitOk,cur.init,ok]

theorem firstControl {id : Nat} (good : Closed p)
    (hit : Raw.beginAt cur p id = some cfg) : Control cur p cfg := by
  simp only [Raw.beginAt,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at hit
  obtain ⟨f,index,code,body,rfl⟩ := hit
  exact ⟨fresh (good _ _ _ index body),by simp⟩

theorem acting (ok : Control cur p cfg) (op : Raw.Op) (allowed : Legal p op) :
    Control cur p (Raw.act cur b cfg op).state := by
  cases op with
  | next | fault | switch => exact ok
  | enter code =>
    exact ⟨push.mpr ⟨by simp only [UnitOk,cur.init]; exact allowed,ok.1⟩,ok.2⟩
  | loop => exact ⟨push.mpr ⟨allowed,ok.1⟩,ok.2⟩
  | jump =>
    simp only [Raw.act]
    split
    · exact ⟨jump ok.1 (by assumption),ok.2⟩
    · exact ok
  | call =>
    simp only [Raw.act]
    split
    · exact ok
    · exact ⟨fresh allowed,List.forall_mem_cons.mpr ok⟩
  | ret =>
    have rest := ok.2
    simp only [Raw.act]
    split
    · exact ok
    · rename_i caller more eq
      rw [eq] at rest
      exact List.forall_mem_cons.mp rest

theorem looping (ok : Control cur p cfg) (tail : Safe cur p k)
    (body : Clear p l.head ∧ Clear p l.body) (phase : Raw.Phase) :
    Control cur p (Raw.phaseStep cur b a cfg k l phase).state := by
  cases phase with
  | top =>
    simp only [Raw.phaseStep]
    split
    · exact ok
    · exact ⟨push.mpr ⟨by simp only [UnitOk,cur.init]; exact body.1,push.mpr ⟨body,tail⟩⟩,ok.2⟩
  | head =>
    simp only [Raw.phaseStep]
    split
    · exact ok
    · split
      · exact ⟨push.mpr ⟨by simp only [UnitOk,cur.init]; exact body.2,push.mpr ⟨body,tail⟩⟩,ok.2⟩
      · exact ⟨tail,ok.2⟩
  | body => exact ⟨push.mpr ⟨body,tail⟩,ok.2⟩

#print axioms jump
#print axioms firstControl
#print axioms acting
#print axioms looping
end Makoto.S1.Cooperative.Network.Registry
