import StackPatch

namespace Windows

private def safeAccess (p : Image) (s : State) (cut : Nat) (addr : Expr) (n : Nat) :=
  (eval p s addr).all (fun v => below cut v n)

def safeExpr (p : Image) (s : State) (cut : Nat) : Expr → Bool
  | .lit _ | .reg _ => true
  | .load n a => safeExpr p s cut a && safeAccess p s cut a n
  | .low _ a => safeExpr p s cut a
  | .merge _ a b | .bin _ a b => safeExpr p s cut a && safeExpr p s cut b
  | .choose c a b => safeExpr p s cut c && safeExpr p s cut a && safeExpr p s cut b

def safeEffect (p : Image) (s : State) (cut : Nat) : Effect → Bool
  | .set _ a | .jump a | .require a => safeExpr p s cut a
  | .store n a b => safeExpr p s cut a && safeExpr p s cut b && safeAccess p s cut a n

private theorem allow (p : Image) (s : State) (cut : Nat) (a : Expr) (n : Nat)
    (ok : safeAccess p s cut a n = true) (addr : Val) (ha : eval p s a = some addr) :
    below cut addr n = true := by
  simpa [safeAccess, ha] using ok

private theorem patch_eval (p : Image) (s : State) (cut value : Nat) (a : Expr)
    (ok : safeExpr p s cut a = true) : eval p (patch cut value s) a = eval p s a := by
  induction a <;> simp only [safeExpr, Bool.and_eq_true] at ok <;> simp only [eval]
  case load n a ih =>
    rw [ih ok.1]
    apply Option.bind_congr
    intro v hv
    exact patch_load p s cut value v n (allow p s cut a n ok.2 v hv)
  case low _ _ ih => rw [ih ok]
  case merge _ _ _ ia ib => rw [ia ok.1, ib ok.2]
  case bin _ _ _ ia ib => rw [ia ok.1, ib ok.2]
  case choose _ _ _ ic ia ib => rw [ic ok.1.1, ia ok.1.2, ib ok.2]
  all_goals rfl

-- Lift a change of accumulator through the instruction's effect loop.
-- Both early termination and failure must agree at every step.
private def mapStep {α : Type} (f : α → α) : ForInStep α → ForInStep α
  | .yield x => .yield (f x)
  | .done x => .done (f x)

private theorem forIn_offset {α β : Type} {es : List α} {initial : β}
    {body shifted : α → β → Option (ForInStep β)} (f : β → β)
    (move : ∀ e ∈ es, ∀ r, shifted e (f r) = (body e r).map (mapStep f)) :
    forIn es (f initial) shifted = (forIn es initial body).map f := by
  induction es generalizing initial with
  | nil => rfl
  | cons e es ih =>
    simp only [List.forIn_cons, move e (List.mem_cons_self ..), Option.bind_eq_bind, Option.map_bind, Option.bind_map]
    apply Option.bind_congr
    intro step _
    cases step with
    | done => rfl
    | yield x => exact ih (fun i h => move i (List.mem_cons_of_mem _ h))

private theorem bind_forIn_offset {α β γ : Type} {es : List α} {initial : β}
    {body shifted : α → β → Option (ForInStep β)} {finish finish' : β → Option γ}
    (f : β → β) (g : γ → γ)
    (move : ∀ e ∈ es, ∀ r, shifted e (f r) = (body e r).map (mapStep f))
    (last : ∀ r, finish' (f r) = (finish r).map g) :
    (forIn es (f initial) shifted >>= finish') = (forIn es initial body >>= finish).map g := by
  rw [forIn_offset f move, Option.bind_eq_bind, Option.bind_map, Option.map_bind]
  exact Option.bind_congr (fun r _ => last r)

theorem patch_execute (p : Image) (s : State) (cut value : Nat) (i : Insn)
    (ok : i.effects.all (safeEffect p s cut) = true) :
    execute p (patch cut value s) i = (execute p s i).map (patch cut value) := by
  unfold execute
  refine bind_forIn_offset (es := i.effects) (initial := ⟨p.limit, {s with pc := .image i.next}⟩)
    (fun r : MProd Nat State => ⟨r.fst, patch cut value r.snd⟩)
    (patch cut value) ?_ ?_
  · intro e mem r
    have safe := List.all_eq_true.mp ok e mem
    cases e <;> simp only [safeEffect, Bool.and_eq_true] at safe
    case store n a b =>
      simp only [patch_eval p s cut value a safe.1.1, patch_eval p s cut value b safe.1.2,
        Option.bind_eq_bind, Option.pure_def, Option.map_bind, Function.comp_def]
      apply Option.bind_congr
      intro target ht
      simp only [patch_store p r.snd cut value target n _ (allow p s cut a n safe.2 target ht),
        Option.bind_map, Function.comp_def]
      split <;> simp only [Option.map_bind, Function.comp_def, Option.map_some] <;> rfl
    all_goals simp only [patch_eval p s cut value _ safe, Option.bind_eq_bind, Option.pure_def,
      Option.map_bind, Function.comp_def, Option.map_some, Option.bind_some] <;> rfl
  · intro r
    simp only [Option.bind_eq_bind, Option.pure_def, Option.map_bind, Function.comp_def, Option.map_some]
    cases r with
    | mk n t =>
      have commutes (a b : Nat) : (patch cut value t).stack.clear a b =
          {t.stack.clear a b with bytes := patchBytes cut value (t.stack.clear a b).bytes} := by
        unfold Storage.clear
        split <;> rfl
      simp only [commutes]
      rfl

end Windows
