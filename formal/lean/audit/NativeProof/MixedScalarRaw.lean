import audit.NativeProof.MixedScalar
import audit.NativeProof.DirectFormulaRaw
import audit.NativeProof.MixedIntegerRaw
import audit.NativeProof.RawGroundInfix

namespace NativeProof.MixedScalarRaw
open DirectFormula RawGround MixedLogic BinderRead

abbrev Names := Nat → Option SortTag

def cmp : MixedCompare.Op → Infix
  | .lt => .lt | .le => .le | .gt => .gt | .ge => .ge | .eq => .eq | .ne => .ne

def logic : Operator → Infix
  | .conj => .and | .disj => .or | .iff => .iff | .imp => .imp | .eq => .eq | .ne => .ne

def tagKind : SortTag → RawGround.Kind | .prop => .proposition | .bool => .boolean

def raw : MixedScalar.Term t → Raw
  | .input (.global _ id) => .var id
  | .input (.comparison op a b) => .infixOp (cmp op) (MixedIntegerRaw.raw a) (MixedIntegerRaw.raw b)
  | .localVar _ id => .var id
  | .literal .prop v => .prop v
  | .literal .bool v => .bool v
  | .neg (tag := tag) x => .unary (match tag with | .prop => .notP | .bool => .notB) (raw x)
  | .toBool x => .app (.const "Makoto.toBool") [raw x]
  | .decideBool x => .app (.const "decide") [raw x]
  | .binary op x y => .infixOp (logic op) (raw x) (raw y)
  | .bind (btag := t) id rhs body => .letE id (tagKind t) (raw rhs) (raw body)

def declared (bound : MixedInteger.Decls) (id : Nat) : Bool := (bound id).isSome
def occupied (bound : MixedInteger.Decls) (names : Names) (id : Nat) :=
  declared bound id || (names id).isSome

def define (names : Names) (id : Nat) (t : SortTag) : Names :=
  fun j => if j = id then some t else names j

def numeric (bound : MixedInteger.Decls) (id : Nat) : Bool := (bound id).any fun b => b.2 == .int

/-- Integer let binders can introduce fresh names. Other references must
resolve to the integer declarations visible in this operand. -/
def integerNames (allowed : Nat → Bool) : MixedInteger.Expr → Bool
  | .lit _ => true
  | .var i => allowed i
  | .neg a => integerNames allowed a
  | .bin _ a b => integerNames allowed a && integerNames allowed b
  | .bind i a b => integerNames allowed a && integerNames (fun j => j == i || allowed j) b

/-- Check both operands even for short-circuit operators. The fuel bounds raw
evaluation depth, and occupied IDs include outer declarations of every kind. -/
def qualifiesWith (globals : Bool) (bound : MixedInteger.Decls) : Nat → Names → MixedScalar.Term tag → Bool
  | 0, _, _ => false
  | _+1, names, .input (.global t id) =>
    globals && (names id).isNone && (bound id).map Prod.snd == some (MixedScalar.binderKind t)
  | f+1, names, .input (.comparison _ a b) =>
    let allowed := fun id => (names id).isNone && numeric bound id
    let operand := fun e => MixedIntegerRaw.qualify f (occupied bound names) e &&
      MixedScalar.avoids (fun id => (names id).isSome) e && integerNames allowed e
    operand a && operand b
  | _+1, names, .localVar tag i => names i == some tag
  | _+1, _, .literal _ _ => true
  | f+1, names, .neg e => qualifiesWith globals bound f names e
  | f+1, names, .toBool e | f+1, names, .decideBool e => qualifiesWith globals bound f names e
  | f+1, names, .binary _ a b => qualifiesWith globals bound f names a && qualifiesWith globals bound f names b
  | f+1, names, .bind (btag := t) id a b =>
    !(occupied bound names id) && qualifiesWith globals bound f names a && qualifiesWith globals bound f (define names id t) b

/-- The arbitrary-environment theorem below accepts just the logical names
supplied by its local environment. Source admission can also use declarations. -/
abbrev qualifies (bound : MixedInteger.Decls) (f : Nat) (names : Names) (e : MixedScalar.Term tag) :=
  qualifiesWith false bound f names e

def admitted (f : Nat) (bound : MixedInteger.Decls) (e : MixedScalar.Term tag) :=
  qualifiesWith true bound f (fun _ => none) e

/-- The raw mixed scalar fragment has integer, Bool and Prop values. Only
the corresponding outer bindings can be read by an admitted expression. -/
def environment (bound : MixedInteger.Decls) (rho : Nat → BinderRead.Source α) : RawGround.Env :=
  fun id => do
    let (p,_) ← bound id
    match rho p with
    | .num n => some (.z n) | .boolean b => some (.b b) | .proposition b => some (.p b)
    | .seq _ _ => none

private structure Fits (bound : MixedInteger.Decls) (rho : Nat → BinderRead.Source α)
    (names : Names) (locals : MixedLogic.Locals Bool) (env : RawGround.Env) : Prop where
  numbers : ∀ i n, MixedScalar.numbers bound rho i = some n → env i = some (.z n)
  localsAt : ∀ i t b, locals i = some (t,b) → env i = some (ofSort t b)
  fresh : ∀ i, occupied bound names i = false → env i = none

private theorem fits_initial (bound : MixedInteger.Decls) (rho : Nat → BinderRead.Source α) :
    Fits bound rho (fun _ => none) (fun _ => none) (environment bound rho) := by
  constructor
  · intro i n done
    cases decl : bound i with
    | none => simp [MixedScalar.numbers,decl] at done
    | some binding =>
      obtain ⟨p,t⟩ := binding
      cases val : rho p <;> simp [MixedScalar.numbers,decl,val] at done
      case num z =>
        subst n; simp [environment,decl,val]
  · simp
  · intro i vacant
    cases decl : bound i <;> simp_all [occupied,declared,environment]

private theorem Fits.extend (h : Fits bound rho names locals env) (id : Nat) (t : SortTag) (v : Bool)
    (vacant : occupied bound names id = false) :
    Fits bound rho (define names id t) (MixedLogic.put locals id t v) (RawGround.assign env id (ofSort t v)) := by
  have absent : bound id = none := by
    cases b : bound id <;> simp_all [occupied,declared]
  constructor
  · intro j n value
    by_cases same : j=id
    · subst j; simp [MixedScalar.numbers,absent] at value
    · simpa [RawGround.assign,same] using h.numbers j n value
  · intro j k b value
    by_cases same : j=id
    · subst j; simp [MixedLogic.put] at value
      obtain ⟨rfl,rfl⟩ := value
      simp [RawGround.assign]
    · exact (show RawGround.assign env id (ofSort t v) j = env j by simp [RawGround.assign,same]).trans
        (h.localsAt j k b (by simpa [MixedLogic.put,same] using value))
  · intro j free
    by_cases same : j=id
    · subst j; simp [occupied,define] at free
    · simpa [RawGround.assign,same] using h.fresh j (by simpa [occupied,define,same] using free)

private def GlobalsFit (bound : MixedInteger.Decls) (rho : Nat → Source α) (env : RawGround.Env) :=
  ∀ t i v, MixedScalar.globalValue bound rho t i = some v → env i = some (ofSort t v)

private theorem globals_initial (bound : MixedInteger.Decls) (rho : Nat → Source α) :
    GlobalsFit bound rho (environment bound rho) := by
  intro t i b found
  cases h : bound i with
  | none => simp [MixedScalar.globalValue,h] at found
  | some pair =>
    obtain ⟨p,k⟩ := pair
    cases t <;> cases val : rho p <;>
      simp_all [MixedScalar.globalValue,MixedScalar.logicalValue,environment,ofSort]

private theorem globals_extend (fit : GlobalsFit bound rho env) (id : Nat) (v : V)
    (vacant : occupied bound names id = false) : GlobalsFit bound rho (RawGround.assign env id v) := by
  intro t j b h
  by_cases same : j=id
  · subst j
    have absent : bound id = none := by cases d : bound id <;> simp_all [occupied,declared]
    simp [MixedScalar.globalValue,absent] at h
  · simpa [RawGround.assign,same] using fit t j b h

private theorem raw_logic (op : Operator) (x y : Raw) (env : RawGround.Env) (f : Nat) (a b : Bool)
    (l : original f x env = some (ofSort op.input a)) (r : original f y env = some (ofSort op.input b)) :
    original (f+1) (.infixOp (logic op) x y) env = some (.p (interpretation op a b)) := by
  change (original f x env).bind (fun u => match early (logic op) u with
    | some v => some v | none => (original f y env).bind (combine (evaluator sourceInstruction) (logic op) u)) = _
  rw [l,r]
  cases op <;> cases a <;> cases b <;> rfl

private instance (op : MixedCompare.Op) (x y : Int) : Decidable (MixedCompare.relation op x y) := by
  cases op <;> unfold MixedCompare.relation <;> infer_instance

private theorem raw_comparison (op : MixedCompare.Op) (a b : Raw) (env : RawGround.Env) (f : Nat) (x y : Int)
    (l : original f a env = some (.z x)) (r : original f b env = some (.z y)) :
    original (f+1) (.infixOp (cmp op) a b) env = some (.p (decide (MixedCompare.relation op x y))) := by
  change (original f a env).bind (fun u => match early (cmp op) u with
    | some v => some v | none => (original f b env).bind (combine (evaluator sourceInstruction) (cmp op) u)) = _
  rw [l,r]
  change combine (evaluator sourceInstruction) (cmp op) (.z x) (.z y) = _
  rw [integer_source]
  cases op <;> rfl

private theorem tagged (tag : SortTag) (v : Bool) :
    carrier (ofSort tag v) = some (tagKind tag) := by cases tag <;> rfl

private theorem visit_with_globals (globals : Bool) (f : Nat) (bound : MixedInteger.Decls) (rho : Nat → BinderRead.Source α)
    (e : MixedScalar.Term tag) (names : Names) (locals : MixedLogic.Locals Bool) (env : RawGround.Env)
    (safe : qualifiesWith globals bound f names e = true)
    (globalFit : globals = true → GlobalsFit bound rho env)
    (numFit : ∀ i n, MixedScalar.numbers bound rho i = some n → env i = some (.z n))
    (localFit : ∀ i t v, locals i = some (t,v) → env i = some (ofSort t v))
    (fresh : ∀ i, occupied bound names i = false → env i = none)
    (v : Bool) (done : MixedLogic.evaluate (MixedScalar.evaluateInput bound rho) (declared bound) locals e = some v) :
    original f (raw e) env = some (ofSort tag v) := by
  induction f generalizing tag names locals env v with
  | zero => contradiction
  | succ f ih =>
    cases e with
    | input x =>
      cases x with
      | global t id =>
        have allowed : globals = true := by
          simp only [qualifiesWith,Bool.and_eq_true] at safe
          exact safe.1.1
        exact (show original (f+1) (.var id) env = env id by
          cases val : env id <;> simp [original,walk,fromOption,evaluator,val]).trans (globalFit allowed _ id v done)
      | comparison op a b =>
        simp only [qualifiesWith,Bool.and_eq_true] at safe
        simp only [MixedLogic.evaluate,MixedScalar.evaluateInput,bind,Option.bind_eq_some_iff,
          Option.pure_def,Option.some.injEq] at done
        obtain ⟨x,hx,y,hy,rfl⟩ := done
        apply raw_comparison
        · exact MixedIntegerRaw.original_value f _ a _ env x safe.1.1.1 numFit fresh hx
        · exact MixedIntegerRaw.original_value f _ b _ env y safe.2.1.1 numFit fresh hy
    | localVar tag id =>
      simp only [MixedLogic.evaluate,MixedLogic.lookupVar,bind,Option.bind_eq_some_iff] at done
      obtain ⟨⟨k,b⟩,h,tail⟩ := done
      split at tail
      next eq => cases eq; cases tail; exact (show original (f+1) (.var id) env = env id by
        cases val : env id <;> simp [original,walk,fromOption,evaluator,val]).trans (localFit id _ _ h)
      next => contradiction
    | literal _ b => injection done with eq; subst v; cases tag <;> rfl
    | neg p =>
      have sub := Option.map_eq_some_iff.mp done
      obtain ⟨a,ha,rfl⟩ := sub
      have val := ih p names locals env safe globalFit numFit localFit fresh a ha
      cases tag <;> change (original f (raw p) env).bind _ = _ <;> rw [val] <;> rfl
    | toBool p | decideBool p =>
      have val := ih p names locals env safe globalFit numFit localFit fresh v done
      change (evaluator sourceInstruction).bind (visitArgs (evaluator sourceInstruction)
        (fun x => original f x env) [raw p]) _ = _
      simp only [visitArgs,evaluator,Option.bind_some] at *
      rw [val]; rfl
    | binary op a b =>
      simp only [qualifiesWith,Bool.and_eq_true] at safe
      obtain ⟨sa,sb⟩ := safe
      simp only [MixedLogic.evaluate,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at done
      obtain ⟨p,hp,q,hq,rfl⟩ := done
      exact raw_logic op _ _ env f p q (ih a names locals env sa globalFit numFit localFit fresh p hp)
        (ih b names locals env sb globalFit numFit localFit fresh q hq)
    | @bind t _ id rhs body =>
      simp only [qualifiesWith,Bool.and_eq_true,Bool.not_eq_true'] at safe
      obtain ⟨⟨vacant,sa⟩,sb⟩ := safe
      simp only [MixedLogic.evaluate,bind,Option.bind_eq_some_iff] at done
      obtain ⟨b,hb,bodyOK⟩ := done
      split at bodyOK
      · contradiction
      · have x := ih rhs names locals env sa globalFit numFit localFit fresh b hb
        have outer : Fits bound rho names locals env := ⟨numFit,localFit,fresh⟩
        have inner := outer.extend id t b vacant
        have y := ih body _ _ _ sb (fun allowed => globals_extend (globalFit allowed) id _ vacant) inner.numbers inner.localsAt inner.fresh v bodyOK
        change (original f (raw rhs) env).bind _ = _
        rw [x]
        simpa [tagged, fresh id vacant] using y

theorem visit_original (f : Nat) (bound : MixedInteger.Decls) (rho : Nat → BinderRead.Source α)
    (e : MixedScalar.Term tag) (names : Names) (locals : MixedLogic.Locals Bool) (env : RawGround.Env)
    (safe : qualifies bound f names e = true)
    (numFit : ∀ i n, MixedScalar.numbers bound rho i = some n → env i = some (.z n))
    (localFit : ∀ i t v, locals i = some (t,v) → env i = some (ofSort t v))
    (fresh : ∀ i, occupied bound names i = false → env i = none)
    (v : Bool) (done : MixedLogic.evaluate (MixedScalar.evaluateInput bound rho) (declared bound) locals e = some v) :
    original f (raw e) env = some (ofSort tag v) :=
  visit_with_globals false f bound rho e names locals env safe (by simp) numFit localFit fresh v done

theorem original_value (f : Nat) (bound : MixedInteger.Decls) (rho : Nat → BinderRead.Source α)
    (e : MixedScalar.Term tag) (v : Bool) (safe : admitted f bound e = true)
    (done : MixedScalar.source bound rho e = some v) :
    original f (raw e) (environment bound rho) = some (ofSort tag v) := by
  have matchEnv := fits_initial bound rho
  exact visit_with_globals true f bound rho e _ _ _ safe (fun _ => globals_initial bound rho) matchEnv.numbers matchEnv.localsAt matchEnv.fresh v done

theorem original_iff (f : Nat) (bound : MixedInteger.Decls) (rho : Nat → BinderRead.Source α)
    (e : MixedScalar.Term tag) (v b : Bool) (safe : admitted f bound e = true)
    (defined : MixedScalar.source bound rho e = some b) :
    original f (raw e) (environment bound rho) = some (ofSort tag v) ↔ b = v := by
  rw [original_value f bound rho e b safe defined]
  cases tag <;> simp [ofSort]

private def exampleDecl : MixedInteger.Decls := fun i => if i = 1 then some (0,.int) else none

private def exampleTerm : MixedScalar.Term .prop :=
  .bind 9 (.toBool (.input (.comparison .le (.lit 0) (.bind 2 (.var 1) (.var 2)))))
    (.binary .eq (.localVar .bool 9) (.literal .bool true))

/-- One nested integer let and one Boolean let share the lexical namespace.
The free integer can make the same raw proposition either true or false. -/
theorem lexical_controls :
    admitted 8 exampleDecl exampleTerm = true ∧
    original 8 (raw exampleTerm) (environment exampleDecl (fun _ => (Source.num 4 : Source Unit))) = some (.p true) ∧
    original 8 (raw exampleTerm) (environment exampleDecl (fun _ => (Source.num (-4) : Source Unit))) = some (.p false) := by
  refine ⟨by decide,original_value _ _ _ _ _ (by decide) (by decide),
    original_value _ _ _ _ _ (by decide) (by decide)⟩

/-- Sort errors, names used outside their scope, redeclarations and an
oversized integer literal in a short-circuited branch all fail admission. -/
theorem rejection_controls :
    admitted 3 exampleDecl (.bind 9 (.literal .bool true) (.localVar .prop 9)) = false ∧
    admitted 4 exampleDecl (.bind 9 (.literal .bool true) (.input (.comparison .eq (.var 9) (.lit 0)))) = false ∧
    admitted 6 exampleDecl (.bind 9 (.literal .bool true)
      (.input (.comparison .eq (.bind 9 (.lit 0) (.var 9)) (.lit 0)))) = false ∧
    admitted 4 exampleDecl (.input (.comparison .eq (.var 2) (.lit 0))) = false ∧
    admitted 3 exampleDecl (.binary .conj (.literal .prop false)
      (.input (.comparison .eq (.lit (2^127)) (.lit 0)))) = false ∧
    admitted 3 exampleDecl exampleTerm = false := by decide

end NativeProof.MixedScalarRaw
