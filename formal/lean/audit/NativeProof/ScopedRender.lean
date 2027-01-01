import audit.NativeProof.PointwiseCopy

namespace NativeProof.ScopedRender
open PointwiseIds PointwiseCopy

-- Choices of the let renderer, checked by lowering.sh scoped_render.
def keepRecursive : Bool := true
def bindFresh : Bool := true
def rhsFirst : Bool := true
def inlineRhs : Bool := true
-- End of render choices.

/-- An integer-data fragment of Core specs. Source IDs index bound-map entries;
target IDs record fresh Ukehi Bv identities when the renderer keeps the let. -/
inductive Spec where
  | bound (src : Nat)
  | int (literal : Nat)
  | bind (src target : Nat) (rhs body : Spec)

def original : Spec → E
  | .bound x => .var x
  | .int n => .atom n
  | .bind x _ a b => .letE x (original a) (original b)

def render (recursive : Bool) (env : Env) : Spec → Option E
  | .bound x => env x
  | .int n => some (.atom n)
  | .bind x fresh a b => do
    let v ← render recursive env a
    if recursive == keepRecursive then
      let body ← render recursive (put env x (some (if bindFresh then .var fresh else v))) b
      return if rhsFirst then .letE fresh v body else .letE fresh body v
    else render recursive (put env x (some (if inlineRhs then v else .atom 0))) b

def distinct (used : Nat → Bool) : Spec → Prop
  | .bound _ | .int _ => True
  | .bind x _ a b => used x = false ∧ distinct used a ∧ distinct (put used x true) b

private theorem marked (env : Env) (x : Nat) (v : E) :
    (fun j => (put env x (some v) j).isSome) = put (fun j => (env j).isSome) x true := by
  funext j; by_cases eq : j = x <;> simp [put,eq]

/-- In the ordinary renderer each lookup copies the rendered initializer.
For distinct active Core IDs this is the existing verified substitution. -/
theorem inline_copy (s : Spec) (env : Env) (slots : distinct (fun i => (env i).isSome) s) :
    render false env s = copy env (original s) := by
  induction s generalizing env with
  | bound x => cases h : env x <;> simp [render,original,copy,h,PointwiseCopySource.boundOnly]
  | int => rfl
  | bind x fresh rhs body rh bh =>
    obtain ⟨free,left,right⟩ := slots
    cases h : render false env rhs with
    | none =>
      simp [render,original,copy,h,← rh env left,PointwiseCopySource.letRhs]
    | some v =>
      have child := bh (put env x (some v)) (by rwa [marked])
      simp [render,keepRecursive,inlineRhs,original,copy,← rh env left,h,free,PointwiseCopySource.letRhs,
        PointwiseCopySource.insertCopied,child]

theorem inline_sound (m : World V) (src dst : Nat → V) (env : Env) (e : Spec) (t : E)
    (slots : distinct (fun i => (env i).isSome) e) (agree : Rel m src dst env)
    (ok : render false env e = some t) : eval m dst t = eval m src (original e) :=
  copy_sound m src dst env agree _ t ((inline_copy e env slots).symm.trans ok)

/-- The emitter's supplied fresh ID lies above target variables of the
incoming environment, including enclosing lets. Earlier RHS bindings have
already gone out of scope when the fresh variable is introduced. -/
def freshFrom (floor : Nat) : Spec → Prop
  | .bound _ | .int _ => True
  | .bind _ target a b => floor ≤ target ∧ freshFrom floor a ∧ freshFrom (target+1) b

abbrev Renaming := Nat → Option Nat
def asVars (ren : Renaming) : Env := fun i => (ren i).map E.var

private theorem mapped (ren : Renaming) (i j : Nat) :
    put (asVars ren) i (some (.var j)) = asVars (put ren i (some j)) := by
  funext k; by_cases eq : k=i <;> simp [put,eq,asVars]

/-- Explicit lets use fresh target IDs while preserving the same lexical
values as the Core IDs; every initializer is interpreted before binding. -/
theorem recursive_sound (m : World V) (e : Spec) (ren : Renaming) (src dst : Nat → V) (floor : Nat)
    (fresh : freshFrom floor e) (bounded : ∀ i j, ren i = some j → j < floor)
    (agree : ∀ i j, ren i = some j → dst j = src i) (t : E)
    (ok : render true (asVars ren) e = some t) : eval m dst t = eval m src (original e) := by
  induction e generalizing ren src dst floor t with
  | bound i =>
    cases h : ren i with
    | none => simp [render,asVars,h] at ok
    | some j => simp [render,asVars,h] at ok; subst t; exact agree i j h
  | int n => simp [render] at ok; subst t; rfl
  | bind i j a b ah bh =>
    obtain ⟨large,freshA,freshB⟩ := fresh
    cases rhs : render true (asVars ren) a with
    | none => simp [render,keepRecursive,bindFresh,rhsFirst,rhs] at ok
    | some v =>
      let next := put ren i (some j)
      cases body : render true (asVars next) b with
      | none => simp [render,keepRecursive,bindFresh,rhsFirst,rhs,mapped,← show next = put ren i (some j) from rfl,body] at ok
      | some w =>
        simp [render,keepRecursive,bindFresh,rhsFirst,rhs,mapped,← show next = put ren i (some j) from rfl,body] at ok
        subst t
        have eqv := ah ren src dst floor freshA bounded agree v rhs
        have under : ∀ x y, next x = some y → y < j + 1 := by
          intro x y h
          by_cases eq : x = i
          · subst x; simp [next,put] at h; omega
          · simp [next,put,eq] at h; have := bounded x y h; omega
        apply bh next (put src i (eval m src (original a))) (put dst j (eval m dst v)) (j+1)
          freshB under _ w body
        intro x y h
        by_cases eq : x = i
        · subst x; simp [next,put] at h; subst y; simpa [put] using eqv
        · simp [next,put,eq] at h
          have lt := bounded x y h
          have ne : y ≠ j := by omega
          simpa [put,eq,ne] using agree x y h

theorem both_modes (m : World V) (e : Spec) (ren : Renaming) (src dst : Nat → V) (floor : Nat)
    (slots : distinct (fun i => ((asVars ren) i).isSome) e) (fresh : freshFrom floor e)
    (bounded : ∀ i j, ren i = some j → j < floor)
    (agree : ∀ i j, ren i = some j → dst j = src i) (a b : E)
    (plain : render false (asVars ren) e = some a) (rec : render true (asVars ren) e = some b) :
    eval m dst a = eval m src (original e) ∧ eval m dst b = eval m src (original e) := by
  refine ⟨inline_sound _ _ _ _ _ _ slots ?_ plain,recursive_sound _ _ _ _ _ _ fresh bounded agree _ rec⟩
  intro x v hit
  cases h : ren x with
  | none => simp [asVars,h] at hit
  | some j => simp [asVars,h] at hit; subst v; exact agree _ _ h

/-- These source binders may carry the same spelling. Their distinct Core
IDs determine which occurrence refers to the outer value. -/
private def nested := Spec.bind 1 10 (.bound 0) (.bind 2 11 (.bound 1) (.bound 2))
private def initial := asVars (fun x => if x=0 then some 5 else none)

theorem nested_ordinary : render false initial nested = some (.var 5) := rfl
theorem nested_recursive : render true initial nested =
    some (.letE 10 (.var 5) (.letE 11 (.var 10) (.var 11))) := rfl

end NativeProof.ScopedRender
