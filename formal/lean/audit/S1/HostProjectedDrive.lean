import HostProjectedProgress

/-! Extend complete successful runs, on either cursor. Each live
    prefix consumes at most one fresh backing name per step, across
    the mixed engine's ordinary allocations and direct projections. -/
namespace Makoto.S1.HostReserve.Projected
open Schema Raw Full HostLive
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {st mid u : Static.St} {s h t : Store}
    {k : StmtKind} {dst i fresh : Nat} {q : Schema.Place} {o : Schema.Operand}

open HostBox
variable {C : Type} {cur : Raw.Cursor C} {b : Budget} {n : Nat}
    {obs : Machine.Obs} {oracle : Heap.Oracle} {stack : Spine C}
    {m z : HostBox.Memory obs} {e : HostBox.Change obs}
    {out : Answer C (HostBox.Memory obs) Full.Value} {c v : Raw.Config C}

theorem extendsEffect (ok : effectAt cur (HostReserve.engine obs oracle) p f m stack = .ok e) :
    effectAt cur (engine obs oracle) p f m stack = .ok e := by
  match stack with
  | [] => exact ok
  | .loop _ phase _ :: _ => cases phase <;> exact ok
  | .block x :: _ =>
    rw [effectAt] at ok ⊢
    cases found : cur.fetch x with
    | none => rw [found] at ok; exact ok
    | some pair =>
      obtain ⟨stmt,_⟩ := pair
      rw [found] at ok
      exact extendsSuccess ok

theorem extendsDrive
    (ok : drive cur (HostReserve.engine obs oracle) p f b n c m = .success out) :
    drive cur (engine obs oracle) p f b n c m = .success out := by
  induction n generalizing c m out with
  | zero => contradiction
  | succ n ih =>
    rw [drive] at ok ⊢
    dsimp only at ok ⊢
    split at ok <;> try contradiction
    rename_i paid
    split at ok <;> try contradiction
    rename_i d effect
    rw [if_neg paid,extendsEffect effect]
    simp only [engine] at ok ⊢
    split at ok <;> try contradiction
    rename_i valid
    rw [if_pos valid]
    split at ok <;> try contradiction
    · cases rest : drive cur (HostReserve.engine obs oracle) p f b n
          (Raw.step cur p b d.advice c).state d.data with
      | rejected => rw [rest] at ok; contradiction
      | success ans =>
        rw [rest] at ok
        cases ok
        exact congrArg (Full.Outcome.before d) (ih rest)
    · exact ok

theorem classified (ok : effectAt cur (engine obs oracle) p f m stack = .ok e) :
    effectAt cur (HostReserve.engine obs oracle) p f m stack = .ok e ∨
    BoxOracle.Flow oracle (box m) (box e.data) ∧ m.stock.length ≤ e.data.stock.length+1 := by
  match stack with
  | [] => exact .inl ok
  | .loop _ phase _ :: _ => cases phase <;> exact .inl ok
  | .block x :: _ =>
    rw [effectAt] at ok ⊢
    cases found : cur.fetch x with
    | none => rw [found] at ok; exact .inl ok
    | some pair =>
      obtain ⟨stmt,_⟩ := pair
      rw [found] at ok
      rcases casesOf ok with base | ⟨r,x,_,_,t,_,stock,_,rfl⟩
      · exact .inl base
      exact .inr (transfer (x.site r) oracle stock t)

theorem budget (path : Live cur (engine obs oracle) p f b n c m v z) :
    m.stock.length ≤ z.stock.length + n := by
  induction path with
  | here => exact Nat.le_refl _
  | more go _ ih =>
    rcases classified go.1 with base|reservation
    · have ordinary : Go cur (HostReserve.engine obs oracle) p f b _ _ _ := ⟨base,go.2⟩
      have used := HostReserve.budget (Live.more ordinary (.here _ _))
      omega
    have used := reservation.2
    omega

#print axioms extendsEffect
#print axioms extendsDrive
#print axioms classified
#print axioms budget
end Makoto.S1.HostReserve.Projected
