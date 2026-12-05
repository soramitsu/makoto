import audit.NativeProof.RawGroundReify

namespace NativeProof.RawGround

inductive Slot where | free | proof | data (k : Kind) deriving DecidableEq
abbrev Context := Nat → Slot
def place (Γ : Context) (i : Nat) (s : Slot) : Context := fun j => if j=i then s else Γ j
def reserve (form : Form) (Γ : Context) : Context :=
  match form.witness with | none => Γ | some i => place Γ i .proof

/-- Erase a logical witness at its actual binder ID when entering either branch.
Its mathematical scope is independent of the ground evaluator's unchanged map. -/
def lexical (form : Form) (ρ : Env) : Env :=
  match form.witness with | none => ρ | some i => fun j => if j=i then none else ρ j

def Fits (Γ : Context) (ρ : Env) : Prop := ∀ i, (Γ i=.free ∨ Γ i=.proof) → ρ i=none

/-- Check both branches even when the dynamic interpreter short-circuits. -/
def scopeSafe : Nat → Raw → Context → Prop
  | 0, _, _ => False
  | f+1, t, Γ =>
    match t with
    | .var i => ∃ k, Γ i=.data k
    | .letE i k rhs body => Γ i=.free ∧ scopeSafe f rhs Γ ∧ scopeSafe f body (place Γ i (.data k))
    | .ite form c a b =>
      (∀ i, form.witness=some i → Γ i=.free) ∧ scopeSafe f c Γ ∧
      scopeSafe f a (reserve form Γ) ∧ scopeSafe f b (reserve form Γ)
    | .app (.const _) xs | .list _ xs => ∀ x ∈ xs, scopeSafe f x Γ
    | .infixOp _ a b => scopeSafe f a Γ ∧ scopeSafe f b Γ
    | .unary _ x => scopeSafe f x Γ
    | .app .. | .unsupported | .const _ => False
    | _ => True

theorem lexical_erasure (form : Form) (Γ : Context) (ρ : Env) (fit : Fits Γ ρ)
    (fresh : ∀ i, form.witness=some i → Γ i=.free) : lexical form ρ=ρ := by
  unfold lexical; split
  · rfl
  · rename_i i h
    funext j; split
    · rename_i eq; subst j; exact (fit i (Or.inl (fresh i h))).symm
    · rfl

private theorem reserve_fits (form : Form) (Γ : Context) (ρ : Env) (fit : Fits Γ ρ)
    (fresh : ∀ i, form.witness=some i → Γ i=.free) : Fits (reserve form Γ) ρ := by
  unfold reserve; split
  · exact fit
  · rename_i i h; intro j v
    by_cases eq : j=i
    · subst j; exact fit i (Or.inl (fresh i h))
    · exact fit j (by simpa [place,eq] using v)

private theorem assign_fits (k : Kind) (Γ : Context) (ρ : Env) (i : Nat) (v : V) (fit : Fits Γ ρ) :
    Fits (place Γ i (.data k)) (assign ρ i v) := by
  intro j hj; by_cases eq : j=i
  · simp [place,eq] at hj
  · simpa [assign,eq] using fit j (by simpa [place,eq] using hj)

private theorem args_congr (a : Algebra M) (xs : List Raw) (fa fb : Raw → M V)
    (ok : ∀ x ∈ xs, fa x=fb x) : visitArgs a fa xs=visitArgs a fb xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [visitArgs]
    rw [ok x (by simp),ih (fun y hy => ok y (by simp [hy]))]

/-- Entering a dependent conditional with its actual lexical scope gives the
same result as Ukehi's proof-erasing execution, for every scoped constructor
tree and outer data valuation. -/
theorem lexical_walk (a : Algebra Option) (f : Nat) (t : Raw) (Γ : Context) (ρ : Env)
    (fit : Fits Γ ρ) (ok : scopeSafe f t Γ) :
    walk lexical a f t ρ=machine a f t ρ := by
  induction f generalizing t Γ ρ with
  | zero => rfl
  | succ f ih =>
    cases t with
    | letE i k x y =>
      obtain ⟨_,rx,ry⟩ := ok
      simp only [machine,walk]
      rw [ih x Γ ρ fit rx]
      congr 1; funext v
      split
      · exact ih y _ _ (assign_fits k Γ ρ i v fit) ry
      · rfl
    | ite form c x y =>
      obtain ⟨fresh,rc,rx,ry⟩ := ok
      simp only [machine,walk]
      rw [ih c Γ ρ fit rc]
      congr 1; funext v
      cases h : trueOf v with
      | none => rfl
      | some b =>
        rw [lexical_erasure form Γ ρ fit fresh]
        cases b
        · simp only [Bool.false_eq_true,↓reduceIte]; rw [ih y _ _ (reserve_fits form Γ ρ fit fresh) ry]
        · simp only [↓reduceIte]; rw [ih x _ _ (reserve_fits form Γ ρ fit fresh) rx]
    | infixOp op x y =>
      obtain ⟨rx,ry⟩ := ok
      simp only [machine,walk]
      rw [ih x Γ ρ fit rx]
      congr 1; funext z
      cases h : early op z with
      | none => rw [ih y Γ ρ fit ry]
      | some => rfl
    | unary op x => simp only [machine,walk]; rw [ih x Γ ρ fit ok]
    | list k xs =>
      simp only [machine,walk]; split
      · rw [args_congr a xs _ _ (fun x hx => ih x Γ ρ fit (ok x hx))]
      · rfl
    | app fn xs =>
      cases fn <;> try contradiction
      simp only [machine,walk]
      rw [args_congr a xs _ _ (fun x hx => ih x Γ ρ fit (ok x hx))]
    | _ => rfl

/-- The declaration of a primitive is checked independently of its value or
of whether either side of a connective will be visited. -/
def signature : Prim → List Kind → Option Kind
  | .number _, [.integer,.integer] | .power,[.integer] => some .integer
  | .word _,[.natural,.boolean,.integer,.integer] | .length,[.integers]
  | .get,[.integers,.integer] => some .integer
  | .eq,[x,y] => if x=y ∧ x≠.other then some .proposition else none
  | .less,[.integer,.integer] | .not,[.proposition]
  | .conjunction,[.proposition,.proposition] | .disjunction,[.proposition,.proposition]
  | .implies,[.proposition,.proposition] | .equiv,[.proposition,.proposition] => some .proposition
  | .decide,[.proposition] => some .boolean
  | .update,[.integers,.integer,.integer] | .subrange,[.integers,.integer,.integer]
  | .push,[.integers,.integer] | .concat,[.integers,.integers] | .replicate,[.natural,.integer] => some .integers
  | _,_ => none

def infixSort : Infix → Kind → Kind → Option Kind
  | .add, .integer,.integer | .sub,.integer,.integer | .mul,.integer,.integer
  | .div,.integer,.integer | .mod,.integer,.integer => some .integer
  | .lt,.integer,.integer | .le,.integer,.integer | .gt,.integer,.integer
  | .ge,.integer,.integer | .and,.proposition,.proposition | .or,.proposition,.proposition
  | .imp,.proposition,.proposition | .iff,.proposition,.proposition => some .proposition
  | .eq,x,y | .ne,x,y => signature .eq [x,y]
  | _,_,_ => none

def infer : Nat → Raw → Context → Option Kind
  | 0,_,_ => none
  | f+1,t,Γ => do
    match t with
    | .var i => match Γ i with | .data k => some k | _ => none
    | .int _ => return .integer
    | .nat _ => return .natural
    | .prop _ => return .proposition
    | .bool _ => return .boolean
    | .unit => return .unit
    | .unary u x =>
      let k ← infer f x Γ
      match u,k with
      | .neg,.integer | .notP,.proposition | .notB,.boolean => some k
      | _,_ => none
    | .infixOp op x y => infixSort op (← infer f x Γ) (← infer f y Γ)
    | .app (.const name) xs => signature (builtin name) (← xs.mapM (fun x => infer f x Γ))
    | .list .integer xs =>
      guard ((← xs.mapM (fun x => infer f x Γ)).all (· == .integer)); return .integers
    | .letE i k rhs body =>
      guard (Γ i==.free && k != .natural && k != .other && (← infer f rhs Γ)==k)
      infer f body (place Γ i (.data k))
    | .ite form c x y =>
      guard ((←infer f c Γ)==.proposition)
      guard (form.witness.all (fun i => Γ i==.free))
      let k ← infer f x (reserve form Γ)
      guard ((←infer f y (reserve form Γ))==k && form.annotation.all (fun a => a==k && a != .natural && a != .other))
      return k
    | _ => none

/-- All source data interpretations use the exact typed binder identities.
Partial environments are allowed. -/
def Typed (Γ : Context) (ρ : Env) : Prop :=
  ∀ i v, ρ i=some v → Γ i=.data (kind v)

theorem typed_fits (Γ : Context) (ρ : Env) (h : Typed Γ ρ) : Fits Γ ρ := by
  intro i bound
  cases val : ρ i with
  | none => rfl
  | some v => have d := h i v val; rcases bound with h | h <;> simp [h] at d

/-- Successful raw evaluation under typed outer data has the same source
value when the independent interpretation introduces lexical proof scopes. -/
theorem scoped_acceptance (cap f : Nat) (t : Raw) (Γ : Context) (ρ : Env) (v : V)
    (ctx : Typed Γ ρ) (scopeOK : scopeSafe f t Γ)
    (ok : machine (evaluator (hostInstruction cap)) f t ρ=some v) :
    walk lexical (evaluator sourceInstruction) f t ρ=some v :=
  (lexical_walk _ _ _ _ _ (typed_fits _ _ ctx) scopeOK).trans (raw_acceptance _ _ _ _ _ ok)

/-- Model exactly the closed-proposition fast path of Bodies::reduce. A
failed, Bool-valued or otherwise non-propositional result cannot rewrite the claim. -/
def computedClaim (cap f : Nat) (t : Raw) : Option Bool :=
  (machine (evaluator (hostInstruction cap)) f t (fun _ => none)).bind trueOf

theorem computed_claim (cap f : Nat) (t : Raw) (b : Bool)
    (scopeOK : scopeSafe f t (fun _ => .free)) (ok : computedClaim cap f t=some b) :
    walk lexical (evaluator sourceInstruction) f t (fun _ => none)=some (.p b) := by
  obtain ⟨v,h,hv⟩ := Option.bind_eq_some_iff.mp ok
  have value : v=.p b := by cases v <;> simp [trueOf] at hv <;> simp [hv]
  subst v
  exact scoped_acceptance _ _ _ _ _ _ (by intro i z hz; contradiction) scopeOK h

/-- Whole-term sort checks include untaken branches and prohibit using a
dependent witness as data or shadowing an active data binder. -/
example : infer 7 (.ite (.dependent 8) (.prop true) (.int 2) (.var 8)) (fun _ => .free)=none := by decide
example : infer 7 (.ite (.dependent 8) (.prop true) (.int 2) (.int 3)) (place (fun _ => .free) 8 (.data .integer))=none := by decide
example : infer 7 (.ite .ordinary (.prop true) (.int 2) (.bool false)) (fun _ => .free)=none := by decide
example : infer 7 (.letE 2 .integer (.int 7) (.letE 3 .integer (.var 2) (.var 3))) (fun _ => .free)=some .integer := by decide
example : computedClaim 65535 7 (.bool true)=none := by decide
example : computedClaim 65535 7 (.infixOp .eq (.int 6) (.int 7))=some false := by decide

end NativeProof.RawGround
