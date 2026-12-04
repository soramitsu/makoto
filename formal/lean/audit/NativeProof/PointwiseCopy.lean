import audit.NativeProof.PointwiseCopySource
import audit.NativeProof.PointwiseIds

namespace NativeProof.PointwiseCopy
open PointwiseIds PointwiseCopySource
abbrev Env := Nat → Option E

mutual
  def copy (env : Env) : E → Option E
    | .var x => (env x).orElse fun _ => if boundOnly then none else some (.var x)
    | .atom a => some (.atom a)
    | .probe => some .probe
    | .op o x y => do
      let a ← copy env x
      let b ← copy env y
      return if binaryOrder then .op o a b else .op o b a
    | .app head args => do return .app (← copy env head) (← copyArgs env args)
    | .letE x rhs body => do
      let a ← if letRhs then copy env rhs else copy env body
      if (env x).isSome then none else copy (put env x (some (if insertCopied then a else rhs))) body
  def copyArgs (env : Env) : Args → Option Args
    | .nil => some .nil
    | .cons h t => do return .cons (← copy env h) (← copyArgs env t)
end

def Rel (m : World V) (src dst : Nat → V) (env : Env) :=
  ∀ x t, env x = some t → eval m dst t = src x

private theorem push (m : World V) (old : Rel m src dst env) (a : E) :
    Rel m (put src x (eval m dst a)) dst (put env x (some a)) := by
  intro j t hit
  by_cases eq : j=x
  · subst j; simp [put] at hit ⊢; subst t; rfl
  · simp [put,eq] at hit ⊢; exact old j t hit

mutual
  theorem copy_sound (m : World V) (src dst : Nat → V) (env : Env) (h : Rel m src dst env)
      (e out : E) (got : copy env e = some out) : eval m dst out = eval m src e := by
    cases e with
    | var x =>
      cases entry : env x with
      | none => simp [copy,entry,boundOnly] at got
      | some value => simp [copy,entry] at got; subst out; exact h x value entry
    | atom a => simp [copy] at got; subst out; rfl
    | probe => simp [copy] at got; subst out; rfl
    | op o x y =>
      cases hx : copy env x with
      | none => simp [copy,hx] at got
      | some l =>
        cases hy : copy env y with
        | none => simp [copy,hx,hy] at got
        | some r =>
          simp [copy,hx,hy,binaryOrder] at got; subst out
          simp [eval,copy_sound m src dst env h x l hx,copy_sound m src dst env h y r hy]
    | app f as =>
      cases hf : copy env f with
      | none => simp [copy,hf] at got
      | some head =>
        cases ha : copyArgs env as with
        | none => simp [copy,hf,ha] at got
        | some bs =>
          simp [copy,hf,ha] at got; subst out
          simp [eval,copy_sound m src dst env h f head hf,args_sound m src dst env h as bs ha]
    | letE x rhs b =>
      cases hr : copy env rhs with
      | none => simp [copy,letRhs,hr] at got
      | some a =>
        cases clash : env x with
        | some v => simp [copy,letRhs,hr,clash] at got
        | none =>
          simp [copy,letRhs,hr,clash,insertCopied] at got
          have bound := push (x:=x) m h a
          have eq := copy_sound m src dst env h rhs a hr
          rw [eq] at bound
          exact copy_sound _ _ _ _ bound b out got
  theorem args_sound (m : World V) (src dst : Nat → V) (env : Env) (h : Rel m src dst env)
      (xs out : Args) (got : copyArgs env xs = some out) : evalArgs m dst out = evalArgs m src xs := by
    cases xs with
    | nil => simp [copyArgs] at got; subst out; rfl
    | cons x t =>
      cases hx : copy env x with
      | none => simp [copyArgs,hx] at got
      | some a =>
        cases ht : copyArgs env t with
        | none => simp [copyArgs,hx,ht] at got
        | some b =>
          simp [copyArgs,hx,ht] at got; subst out
          simp [evalArgs,copy_sound m src dst env h x a hx,args_sound m src dst env h t b ht]
end

def guardExpr (tag : Nat) (condition yes no : E) : E :=
  .app (.atom tag) (.cons condition (.cons yes (.cons no .nil)))

/-- The dependent conditional is copied with its proof binder forbidden.
Once both branches have been copied without an occurrence of the witness,
the original condition chooses its original branch, including off-domain. -/
theorem guard_copy (m : World V) (src dst : Nat → V) (env : Env) (h : Rel m src dst env)
    (c t f nc nt nf : E) (cc : copy env c = some nc) (ct : copy env t = some nt) (cf : copy env f = some nf)
    (tag : Nat) : eval m dst (if guardOrder then guardExpr tag nc nt nf else guardExpr tag nc nf nt) =
    eval m src (guardExpr tag c t f) := by
  simp [guardOrder,guardExpr,eval,evalArgs,copy_sound m src dst env h c nc cc,
    copy_sound m src dst env h t nt ct,copy_sound m src dst env h f nf cf]

/-- An erased dependency on a proof witness preserves the actual Lean
conditional when neither independently copied branch uses that witness. -/
theorem erase_witness (p : Prop) [Decidable p] (yes : p → V) (no : ¬p → V) (a b : V)
    (yesBody : ∀ hp, yes hp = a) (noBody : ∀ hn, no hn = b) :
    dite p yes no = (if p then a else b) := by
  by_cases h : p <;> simp [h,yesBody,noBody]

/-- Build the formal-to-actual substitution from the empty map. Actuals
are interpreted in the caller environment; names in them are never
looked up again as declaration formals. -/
def formals : Env → List Nat → List E → Env
  | env, x::names, a::args => formals (put env x (some a)) names args
  | env,_,_ => env

private theorem formals_rel (m : World V) (src dst : Nat → V) (env : Env) (h : Rel m src dst env)
    (names : List Nat) (args : List E) :
    Rel m (formalValues src names (args.map (eval m dst))) dst (formals env names args) := by
  induction names generalizing env src args with
  | nil => exact h
  | cons x xs ih =>
    cases args with
    | nil => exact h
    | cons a as => exact ih _ _ (push m h a) as

theorem applied (m : World V) (src dst : Nat → V) (names : List Nat) (actuals : List E)
    (body out : E)
    (got : copy (formals (fun _ => none) names (if formalOrder then actuals else actuals.reverse)) body = some out) :
    eval m dst out = eval m (formalValues src names (actuals.map (eval m dst))) body := by
  simp only [formalOrder, ↓reduceIte] at got
  exact copy_sound _ _ _ _ (formals_rel m src dst _ (by intro i t h; cases h) _ _) body out got

private theorem not_written (ρ : Nat → V) (names : List Nat) (vs : List V) (absent : x ∉ names) :
    formalValues ρ names vs x = ρ x := by
  induction names generalizing ρ vs with
  | nil => rfl
  | cons h t ih =>
    cases vs with
    | nil => rfl
    | cons v vals =>
      simp only [List.mem_cons,not_or] at absent
      exact (ih (put ρ h v) vals absent.2).trans (by simp [put,absent.1])

theorem positional (ρ : Nat → V) (fresh : List Nat) (values : List V)
    (unique : fresh.Nodup) (same : fresh.length = values.length) :
    fresh.map (formalValues ρ fresh values) = values := by
  induction fresh generalizing ρ values with
  | nil => cases values <;> simp_all
  | cons f fs ih =>
    cases values with
    | nil => simp at same
    | cons v vs =>
      obtain ⟨absent,other⟩ := List.nodup_cons.mp unique
      have tail := ih (put ρ f v) vs other (by simpa using same)
      have head := not_written (put ρ f v) fs vs absent
      simp [formalValues,head,put,tail]

/-- End-to-end one-step ID theorem. The declaration premise concerns its
*original* typed body under its own original parameter IDs. No equation
about the observed substituted body is assumed. -/
theorem application (m : World V) (tab : PointwiseIds.Table V)
    (ok : Descent.Symbols.Sound (meaning m) tab) (ids : IDs) (ρ : Nat → V) (fit : Fits tab ids ρ)
    (formalNames fresh : List Nat) (freshIds : fresh.Nodup) (head original observed : E)
    (args : Args) (ks : List Nat) (arity : fresh.length = (evalArgs m ρ args).length)
    (copied : copy (formals (fun _ => none) formalNames
        (if formalOrder then fresh.map E.var else (fresh.map E.var).reverse)) original = some observed)
    (argsRead : readArgs tab.lookup ids args = some ks)
    (bodyRead : read tab.lookup (formalIDs ids fresh (if PointwiseIdSource.formalOrder then ks else ks.reverse)) observed = some i)
    (declaration : eval m (formalValues ρ formalNames (evalArgs m ρ args)) original = m.app (eval m ρ head) (evalArgs m ρ args)) :
    tab.values[i]? = some (eval m ρ (.app head args)) := by
  apply expanded m tab ok ids ρ fit head observed fresh args ks argsRead bodyRead
  have h := applied m ρ (formalValues ρ fresh (evalArgs m ρ args)) formalNames (fresh.map E.var) original observed copied
  have projected := positional ρ fresh (evalArgs m ρ args) freshIds arity
  simp only [List.map_map,Function.comp_def,eval] at h
  rw [projected] at h
  exact h.trans declaration

end NativeProof.PointwiseCopy
