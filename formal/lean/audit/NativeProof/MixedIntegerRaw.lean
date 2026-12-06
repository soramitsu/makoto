import audit.NativeProof.DirectFormulaRaw
import audit.NativeProof.MixedInteger

namespace NativeProof.MixedIntegerRaw
open RawGround MixedInteger

def operation : Op → Infix | .add => .add | .sub => .sub | .mul => .mul

def raw : Expr → Raw
  | .lit z => .int z
  | .var i => .var i
  | .neg a => .unary .neg (raw a)
  | .bin op a b => .infixOp (operation op) (raw a) (raw b)
  | .bind i rhs body => .letE i .integer (raw rhs) (raw body)

def occupy (reserved : Nat → Bool) (id : Nat) := fun j => j == id || reserved j

/-- Domain of the raw lexical interpreter. A statement's binder table supplies
reserved IDs, including declarations of carriers other than Int. The check
only examines syntax, signed-literal bounds, scoped IDs and available depth. -/
def qualify : Nat → (Nat → Bool) → Expr → Bool
  | 0, _, _ => false
  | _+1, _, .lit z => decide (-(2^127) ≤ z ∧ z < 2^127)
  | _+1, _, .var _ => true
  | f+1, r, .neg a => qualify f r a
  | f+1, r, .bin _ a b => qualify f r a && qualify f r b
  | f+1, r, .bind id rhs body => !r id && qualify f r rhs && qualify f (occupy r id) body

def operator : Infix → Option Op
  | .add => some .add | .sub => some .sub | .mul => some .mul | _ => none

/-- Recognize the arithmetic constructors of an arbitrary raw term. The
explicit fuel also enforces the depth bound of the lexical interpreter. -/
def decode : Nat → Raw → Option Expr
  | 0, _ => none
  | _+1, .int z => some (.lit z)
  | _+1, .var id => some (.var id)
  | f+1, .unary .neg a => (decode f a).map Expr.neg
  | f+1, .infixOp k a b => do return .bin (← operator k) (← decode f a) (← decode f b)
  | f+1, .letE id .integer rhs body => do return .bind id (← decode f rhs) (← decode f body)
  | _+1, _ => none

theorem parsed (f : Nat) (t : Raw) (e : Expr) (done : decode f t = some e) : raw e = t := by
  induction f generalizing t e with
  | zero => simp [decode] at done
  | succ f ih =>
    cases t with
    | int | var => cases done; rfl
    | unary k a =>
      cases k <;> simp [decode] at done
      obtain ⟨arg,found,rfl⟩ := done; simp [raw,ih _ _ found]
    | infixOp k a b =>
      simp only [decode,bind,Option.bind_eq_some_iff] at done
      obtain ⟨op,selected,x,hx,y,hy,ret⟩ := done; cases ret
      have tag : operation op = k := by cases k <;> simp [operator] at selected <;> subst op <;> rfl
      simp [raw,tag,ih _ _ hx,ih _ _ hy]
    | letE id ty rhs body =>
      cases ty <;> simp only [decode] at done <;> try contradiction
      simp only [bind,Option.bind_eq_some_iff] at done
      obtain ⟨x,hx,y,hy,ret⟩ := done; cases ret; simp [raw,ih _ _ hx,ih _ _ hy]
    | nat | prop | bool | unit | const | app | list | ite | unsupported => simp [decode] at done

def parse (f : Nat) (t : Raw) : Option { e : Expr // raw e = t } :=
  match found : decode f t with
  | some e => some ⟨e,parsed f t e found⟩
  | none => none

def depth : Expr → Nat
  | .lit _ | .var _ => 1
  | .neg a => depth a + 1
  | .bin _ a b | .bind _ a b => max (depth a) (depth b) + 1

/-- Parsing recognizes syntax even outside the arithmetic evaluator’s value
domain. Fuel at the constructor depth suffices for every embedding. -/
theorem parse_at_depth (e : Expr) (f : Nat) (enough : depth e ≤ f) :
    parse f (raw e) = some ⟨e,rfl⟩ := by
  have dec (e : Expr) (f : Nat) (h : depth e ≤ f) : decode f (raw e) = some e := by
    induction e generalizing f with
    | lit z | var z => cases f <;> simp_all [depth,raw,decode]
    | neg a ih =>
      cases f with
      | zero => simp [depth] at h
      | succ k => simp [depth] at h; simp [raw,decode,ih k h]
    | bin op a b ia ib =>
      cases f with
      | zero => simp [depth] at h
      | succ k =>
        simp [depth,Nat.max_le] at h
        have operationOk : operator (operation op) = some op := by cases op <;> rfl
        simp [raw,decode,operationOk,ia k h.1,ib k h.2]
    | bind i rhs body ia ib =>
      cases f with
      | zero => simp [depth] at h
      | succ k => simp [depth,Nat.max_le] at h; simp [raw,decode,ia k h.1,ib k h.2]
  unfold parse; split
  next v h => rw [dec e f enough] at h; cases h; rfl
  next h => rw [dec e f enough] at h; contradiction

theorem parse_complete (f : Nat) (r : Nat → Bool) (e : Expr) (safe : qualify f r e = true) :
    parse f (raw e) = some ⟨e,rfl⟩ := by
  apply parse_at_depth
  induction f generalizing r e with
  | zero => simp [qualify] at safe
  | succ f ih =>
    cases e with
    | var | lit => simp [depth]
    | neg a => simpa [depth] using ih r a safe
    | bin op a b =>
      obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp safe
      simpa [depth,Nat.max_le] using And.intro (ih r a left) (ih r b right)
    | bind id rhs body =>
      obtain ⟨a,right⟩ := Bool.and_eq_true_iff.mp safe
      obtain ⟨_,left⟩ := Bool.and_eq_true_iff.mp a
      simpa [depth,Nat.max_le] using And.intro (ih r rhs left) (ih (occupy r id) body right)

def checked (f : Nat) (reserved : Nat → Bool) (t : Raw) : Option Expr := do
  let e ← decode f t
  if qualify f reserved e then return e else none

/-- The successful mathematical integer evaluation agrees with the raw Ukehi
source interpretation. Arithmetic results may exceed the range of literals. -/
theorem original_value (f : Nat) (reserved : Nat → Bool) (e : Expr) (env : MixedInteger.Env)
    (rho : RawGround.Env) (z : Int) (safe : qualify f reserved e = true)
    (bound : ∀ i n, env i = some n → rho i = some (.z n))
    (fresh : ∀ i, reserved i = false → rho i = none)
    (done : evaluate env e = some z) : DirectFormula.original f (raw e) rho = some (.z z) := by
  induction f generalizing reserved e env rho z with
  | zero => simp [qualify] at safe
  | succ f ih =>
    cases e with
    | lit k =>
      cases done
      have fits : -(2^127) ≤ z ∧ z < 2^127 := by simpa [qualify] using safe
      change (if -(2^127) ≤ z ∧ z < 2^127 then some (V.z z) else none) = some (.z z)
      exact if_pos fits
    | var id =>
      have found := bound id z done
      simp [raw,DirectFormula.original,walk,fromOption,evaluator,found]
    | neg a =>
      obtain ⟨x,first,equal⟩ := Option.map_eq_some_iff.mp done
      subst z
      have h := ih reserved a env rho x safe bound fresh first
      change (DirectFormula.original f (raw a) rho).bind _ = _
      rw [h]
      change some (V.z (0 - x)) = some (.z (-x))
      simp
    | bin op a b =>
      simp only [qualify,Bool.and_eq_true] at safe
      simp only [evaluate,bind,Option.bind_eq_some_iff] at done
      obtain ⟨x,left,y,right,ret⟩ := done
      cases ret
      have ha := ih reserved a env rho x safe.1 bound fresh left
      have hb := ih reserved b env rho y safe.2 bound fresh right
      change (DirectFormula.original f (raw a) rho).bind (fun u =>
        match early (operation op) u with
        | some v => some v
        | none => (DirectFormula.original f (raw b) rho).bind
          (fun v => combine (evaluator sourceInstruction) (operation op) u v)) = _
      rw [ha,hb]
      cases op <;> rfl
    | bind id rhs body =>
      simp only [qualify,Bool.and_eq_true,Bool.not_eq_true'] at safe
      obtain ⟨⟨available,rhsSafe⟩,bodySafe⟩ := safe
      obtain ⟨v,rhsOk,bodyOk⟩ := Option.bind_eq_some_iff.mp done
      have hr := ih reserved rhs env rho v rhsSafe bound fresh rhsOk
      have hb := ih (occupy reserved id) body (MixedInteger.set env id v) (assign rho id (.z v)) z bodySafe
      change (DirectFormula.original f (raw rhs) rho).bind (fun x =>
        if carrier x = some .integer ∧ (rho id).isNone then
          DirectFormula.original f (raw body) (assign rho id x) else none) = _
      rw [hr]
      simp [carrier,RawGround.kind,fresh id available]
      apply hb _ _ bodyOk
      · intro j n lookup
        by_cases same : j = id
        · subst j; simp [MixedInteger.set] at lookup; simp [assign,lookup]
        · simp [MixedInteger.set,same] at lookup; simpa [assign,same] using bound j n lookup
      · intro j notReserved
        obtain ⟨diff,prior⟩ : j ≠ id ∧ reserved j = false := by simpa [occupy] using notReserved
        simpa [assign,diff] using fresh j prior

theorem checked_original (f : Nat) (r : Nat → Bool) (t : Raw) (e : Expr) (env : MixedInteger.Env)
    (rho : RawGround.Env) (z : Int) (accepted : checked f r t = some e)
    (bound : ∀ i n, env i = some n → rho i = some (.z n))
    (fresh : ∀ i, r i = false → rho i = none) (computed : evaluate env e = some z) :
    DirectFormula.original f t rho = some (.z z) := by
  obtain ⟨v,found,ok⟩ := Option.bind_eq_some_iff.mp accepted
  by_cases safe : qualify f r v = true
  · simp [safe] at ok; subst e
    rw [← parsed _ _ _ found]; exact original_value _ _ _ _ _ _ safe bound fresh computed
  · simp [safe] at ok

/-- Distinguish lexical entry, sibling reuse and literal bounds with no
reference to the source valuation. -/
theorem qualification_controls :
    qualify 3 (fun _ => false) (.bind 0 (.lit 5) (.bind 0 (.lit 2) (.var 0))) = false ∧
    qualify 3 (fun _ => false) (.bin .add (.bind 0 (.lit 5) (.var 0)) (.bind 0 (.lit 2) (.var 0))) = true ∧
    qualify 2 (fun _ => false) (.neg (.lit (2^127))) = false ∧
    qualify 1 (fun _ => false) (.neg (.lit 0)) = false := by decide

end NativeProof.MixedIntegerRaw
