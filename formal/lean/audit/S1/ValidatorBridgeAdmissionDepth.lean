import ValidatorBridgeAdmissionCycles

/-! The static type graph can be cyclic while a particular value has a
    finite typing derivation. Every such value eventually passes the
    runtime depth test. This is a per-value bound, with no implied change
    to the runtime's fixed 64 levels. -/
namespace Makoto.S1.ValidatorBridge.Flow.Joins.Admission
open Schema Raw Raw.Full Static
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

def Eventually (P : Nat → Prop) := ∃ n, ∀ k ≥ n, P k

private theorem later {P Q : Nat → Prop} (ok : Eventually P)
    (step : ∀ k, P k → Q (k+1)) : Eventually Q := by
  obtain ⟨n,h⟩ := ok
  refine ⟨n+1,?_⟩
  rintro (_|k) enough
  · omega
  exact step k (h k (by omega))

private theorem together {α : Type} {xs : List α} {P : Nat → α → Prop}
    (each : ∀ x ∈ xs, Eventually fun k => P k x) : Eventually fun k => ∀ x ∈ xs, P k x := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons x xs ih =>
    obtain ⟨a,ha⟩ := each x (List.mem_cons_self)
    obtain ⟨b,hb⟩ := ih fun y mem => each y (List.mem_cons_of_mem x mem)
    exact ⟨max a b,fun k hk => List.forall_mem_cons.mpr ⟨ha k (by omega),hb k (by omega)⟩⟩

private theorem pairs {α β : Type} {xs : List α} {ys : List β} {P : Nat → α → β → Prop}
    (each : ∀ (i : Nat) x y, xs[i]? = some x → ys[i]? = some y → Eventually fun k => P k x y) :
    Eventually fun k => ∀ (i : Nat) x y, xs[i]? = some x → ys[i]? = some y → P k x y := by
  have all : Eventually fun k => ∀ z ∈ xs.zip ys, P k z.1 z.2 := by
    apply together
    rintro ⟨x,y⟩ mem
    obtain ⟨i,a,b⟩ := List.mem_iff_getElem?.mp mem |>.imp fun _ => List.getElem?_zip_eq_some.mp
    exact each i x y a b
  obtain ⟨n,hn⟩ := all
  exact ⟨n,fun k hk i x y a b =>
    hn k hk (x,y) (List.mem_iff_getElem?.mpr ⟨i,List.getElem?_zip_eq_some.mpr ⟨a,b⟩⟩)⟩

variable {p : Schema.Program} {holes : Bool} {ty : Ty} {v : Value}

theorem eventuallyFits (typed : Has p holes ty v) :
    Eventually fun k => fits p holes k ty v = true := by
  induction typed with
  | gap ok => exact ⟨1,by rintro (_|n) h; contradiction; simp [fits,ok]⟩
  | unit | bit | none => exact ⟨1,by rintro (_|n) h; contradiction; simp [fits]⟩
  | number ok => exact ⟨1,by rintro (_|n) h; contradiction; simp [fits,ok]⟩
  | box _ ih | some _ ih => exact later ih fun n h => by simpa only [fits] using h
  | array _ ih =>
    refine later (together ih) ?_
    intro n h
    simpa only [fits,beq_self_eq_true,Bool.true_and,List.all_eq_true] using h
  | slice len _ ih | vec len _ ih =>
    refine later (together ih) ?_
    intro n h
    simpa only [fits,decide_eq_true len,Bool.true_and,List.all_eq_true] using h
  | record found len _ ih =>
    refine later (pairs ih) ?_
    intro n h
    simpa only [fits,found,len,beq_self_eq_true,Bool.true_and,zipAll] using h
  | variant found low len _ ih =>
    refine later (pairs ih) ?_
    intro n h
    simpa only [fits,found,len,beq_self_eq_true,Bool.true_and,zipAll,decide_eq_true low] using h
  | refined found inner ih =>
    refine later ih ?_
    intro n h
    rename_i _ _ value
    cases value with
    | node k xs =>
      unfold fits
      split <;> simp_all
      exact gapOnly inner rfl

theorem valueDepth : Has p holes ty v ↔ Eventually fun k => fits p holes k ty v = true := by
  refine ⟨eventuallyFits,?_⟩
  rintro ⟨n,ok⟩
  exact fitsHas (ok n (Nat.le_refl n))

#print axioms eventuallyFits
#print axioms valueDepth
end Makoto.S1.ValidatorBridge.Flow.Joins.Admission
