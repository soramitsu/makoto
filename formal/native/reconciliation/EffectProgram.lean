import Std

/-!
Semantic transport for effects with values. The input to this theorem is a
pair of programs after symbolic substitution of local computations. A model
assigns meanings to the vocabulary in symbols.json. Its state includes the
registers, replies, live local cells and, if desired, the trace so far.
-/
namespace NiuePay.EffectProgram

set_option autoImplicit false
set_option maxHeartbeats 8000000
variable {A B S T : Type}

inductive Expr where
  | atom (name : Nat)
  | app (f x : Expr)
  | choose (test yes no : Expr)

inductive Stmt where
  | skip
  | action (id : Nat) (args : List Expr)
  | seq (first second : Stmt)
  | cond (test : Expr) (yes no : Stmt)
  | loop (frame : Nat) (asc : Bool) (start stop : Expr)
      (init : List Expr) (body : Stmt) (back : List Expr)

inductive Status where
  | normal | raised | abort
  deriving DecidableEq

abbrev Result (S : Type) := Status × S

def resume (r : Result S) (next : S → Result S) : Result S :=
  if r.1 == .normal then next r.2 else r

def project (state : T → S) (r : Result T) : Result S := (r.1,state r.2)

/-- Every loop has an inclusive limit and unit stride. -/
def indices (asc : Bool) (a b : Int) : List Int :=
  if asc then (List.range (b-a+1).toNat).map (a + ↑·)
  else (List.range (a-b+1).toNat).map (a - ↑·)

structure Model (A S : Type) where
  atom : S → Nat → A
  app : A → A → A
  truth : A → Bool
  number : A → Int
  send : Nat → List A → S → Result S
  index : Nat → Int → S → S
  cells : Nat → List A → S → S
  close : Nat → S → S

def eval (m : Model A S) (s : S) : Expr → A
  | .atom k => m.atom s k
  | .app f x => m.app (eval m s f) (eval m s x)

  | .choose q l r => if m.truth (eval m s q) then eval m s l else eval m s r

def values (m : Model A S) (s : S) (xs : List Expr) := xs.map (eval m s)

def run (m : Model A S) : Stmt → S → Result S
  | .skip, s => (.normal,s)
  | .action k xs, s => m.send k (values m s xs) s
  | .seq x y, s => resume (run m x s) (run m y)
  | .cond x l r, s => if m.truth (eval m s x) then run m l s else run m r s
  | .loop k asc a b init body back, s =>
    let steps := indices asc (m.number (eval m s a)) (m.number (eval m s b))
    let first := m.cells k (values m s init) s
    let final := steps.foldl (fun acc i => resume acc fun t =>
      resume (run m body (m.index k i t)) fun u =>
        (.normal,m.cells k (values m u back) u)) (.normal,first)
    resume final fun u => (.normal,m.close k u)

/-- Laws for individual primitives, independent of the length, control
    flow, register choices and back edges of the execution body. -/
structure Models (s : Model A S) (c : Model B T) (value : B → A) (state : T → S) : Prop where
  atom : ∀ t k, value (c.atom t k) = s.atom (state t) k
  app : ∀ f x, value (c.app f x) = s.app (value f) (value x)
  truth : ∀ x, c.truth x = s.truth (value x)
  number : ∀ x, c.number x = s.number (value x)
  send : ∀ k xs t, project state (c.send k xs t) = s.send k (xs.map value) (state t)
  index : ∀ k i t, state (c.index k i t) = s.index k i (state t)
  cells : ∀ k xs t, state (c.cells k xs t) = s.cells k (xs.map value) (state t)
  close : ∀ k t, state (c.close k t) = s.close k (state t)

variable {s : Model A S} {c : Model B T} {value : B → A} {state : T → S}

theorem expression (law : Models s c value state) (t : T) (x : Expr) :
    value (eval c t x) = eval s (state t) x := by
  induction x with
  | atom => exact law.atom _ _
  | app f x ih jh => simp only [eval,law.app,ih,jh]

  | choose q l r ih il ir =>
    simp only [eval,law.truth,ih]
    split <;> assumption

theorem vector (law : Models s c value state) (t : T) (xs : List Expr) :
    (values c t xs).map value = values s (state t) xs := by
  simp [values, List.map_map, Function.comp_def, expression law]

theorem sequence (st : T → S) {x : Result T} {y : Result S}
    {f : T → Result T} {g : S → Result S}
    (first : project st x = y) (next : ∀ t, project st (f t) = g (st t)) :
    project st (resume x f) = resume y g := by
  subst y
  obtain ⟨k,t⟩ := x
  cases k
  · exact next _
  · rfl
  · rfl

theorem iterations (st : T → S) {f : Result T → Int → Result T} {g : Result S → Int → Result S}
    (step : ∀ t i, project st (f t i) = g (project st t) i) (is : List Int)
    {x : Result T} {y : Result S} (h : project st x = y) :
    project st (is.foldl f x) = is.foldl g y := by
  subst y
  induction is generalizing x with
  | nil => rfl
  | cons i is ih => simp only [List.foldl_cons,ih,step]

theorem program (law : Models s c value state) (p : Stmt) (t : T) :
    project state (run c p t) = run s p (state t) := by
  induction p generalizing t with
  | skip => rfl
  | action k xs => simp only [run,law.send,vector law]
  | seq x y ih jh => exact sequence state (ih t) jh
  | cond q x y ih jh =>
    simp only [run,law.truth,expression law]
    split
    · exact ih _
    · exact jh _
  | loop k asc a b init body back ih =>
    simp only [run,law.number,expression law]
    apply sequence
    · apply iterations
      · intro acc i
        apply sequence state rfl
        intro u
        apply sequence
        · rw [ih,law.index]
        · intro z
          simp only [project,law.cells,vector law]
      · simp only [project,law.cells,vector law]
    · intro u
      simp only [project,law.close]

/-- Checked pairs are definitions of both symbolic results, with their
    instruction order and all terms, after local substitution. -/
structure Pair where
  sail : Stmt
  c : Stmt

theorem pair (law : Models s c value state) (p : Pair) (same : p.c = p.sail) (t : T) :
    project state (run c p.c t) = run s p.sail (state t) := by
  rw [same]
  exact program law _ _

#print axioms expression
#print axioms vector
#print axioms sequence
#print axioms iterations
#print axioms program
#print axioms pair
end NiuePay.EffectProgram
