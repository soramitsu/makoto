import audit.NativeProof.StatementPrinter
import audit.NativeProof.StatementCarrierSource

namespace NativeProof.StatementCarriers
open Lean StatementCarrierSource StatementPrinter

def raw : Ty → Json
  | .unit => .arr #[.str "Unit"]
  | .bool => .arr #[.str "Bool"]
  | .int => .arr #[.str "Int"]
  | .prop => .arr #[.str "Prop"]
  | .list e => .arr #[.str "List", raw e]
  | .vector e => .arr #[.str "Vector", raw e]
  | .map k v => .arr #[.str "Map", raw k, raw v]
  | .set e => .arr #[.str "Set", raw e]
  | .option e => .arr #[.str "Option", raw e]
  | .named module name => .arr #[.str "Named", .str module, .str name]

def height : Ty → Nat
  | .map k v => max (height k) (height v) + 1
  | .list e | .vector e | .set e | .option e => height e + 1
  | _ => 1

/-- The independent raw-syntax printer agrees with the extracted append
operations of the printer for every carrier, including nested type applications and names. -/
theorem carrier_agrees (e : Ty) (fuel : Nat) (enough : height e ≤ fuel) (s : State) :
    (carrier fuel (raw e)).run s = .ok (⟨render e,atomic e,false⟩,s) := by
  induction e generalizing fuel with
  | unit | int | prop | bool | named =>
    cases fuel <;> first | contradiction | rfl
  | map k v ihk ihv =>
    cases fuel with
    | zero => simp [height] at enough
    | succ fuel =>
      have bounds : max (height k) (height v) ≤ fuel := Nat.le_of_succ_le_succ enough
      have key := ihk fuel (Nat.le_trans (Nat.le_max_left _ _) bounds)
      have val := ihv fuel (Nat.le_trans (Nat.le_max_right _ _) bounds)
      change ((carrier fuel (raw k)).run s >>= _) = _
      rw [key]
      change ((carrier fuel (raw v)).run s >>= _) = _
      rw [val]
      simp only [Except.bind,Bind.bind]
      congr 2
  | list e ih | vector e ih | set e ih | option e ih =>
    cases fuel with
    | zero => simp [height] at enough
    | succ fuel =>
      have inner := ih fuel (Nat.le_of_succ_le_succ enough)
      change ((carrier fuel (raw e)).run s >>= _) = _
      rw [inner]
      simp only [Except.bind,Bind.bind]
      congr 2

private theorem both_agree (fuel : Nat) : ∀ e,
    (∀ s, write fuel e = some s → s = render e) ∧
    (∀ s, writeAtomic fuel e = some s → s = wrap e (render e)) ∧
    (2 * height e ≤ fuel + 1 → write fuel e = some (render e)) ∧
    (2 * height e ≤ fuel → writeAtomic fuel e = some (wrap e (render e))) := by
  induction fuel with
  | zero => intro e; cases e <;> simp [write, writeAtomic, height] <;> omega
  | succ fuel ih =>
    intro e
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro s h
      cases e <;> simp only [write, Option.some.injEq, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def] at h
      case list e | vector e | set e | option e =>
        obtain ⟨x, hx, rfl⟩ := h
        rw [(ih e).2.1 x hx]; rfl
      case map k v =>
        obtain ⟨x, hx, y, hy, rfl⟩ := h
        rw [(ih k).2.1 x hx, (ih v).2.1 y hy]; rfl
      all_goals exact h.symm
    · intro s h
      unfold writeAtomic at h
      unfold wrap
      split at h
      next yes => rw [if_pos yes]; exact (ih e).1 s h
      next no =>
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
        obtain ⟨x, hx, rfl⟩ := h
        rw [if_neg no, (ih e).1 x hx]
    · intro enough
      cases e
      case list e | vector e | set e | option e =>
        have inner := (ih e).2.2.2 (by simp only [height] at enough; omega)
        simp [write, inner, render]
      case map k v =>
        have key := (ih k).2.2.2 (by simp only [height] at enough; omega)
        have val := (ih v).2.2.2 (by simp only [height] at enough; omega)
        simp [write, key, val, render]
      all_goals rfl
    · intro enough
      have inner := (ih e).2.2.1 enough
      unfold writeAtomic wrap
      split <;> simp [inner]

/-- The limit of nested calls never changes the text of a carrier. -/
theorem limited_text (fuel : Nat) (e : Ty) (s : String) (done : write fuel e = some s) :
    s = render e := (both_agree fuel e).1 s done

/-- Every carrier of at most half that height is printed. `statement` starts with 20000. -/
theorem limited_total (fuel : Nat) (e : Ty) (enough : 2 * height e ≤ fuel + 1) :
    write fuel e = some (render e) := (both_agree fuel e).2.2.1 enough

theorem operator_agrees (op : Operator) : symbol (operatorTag op) = some (operator op) := by
  cases op <;> rfl

end NativeProof.StatementCarriers
