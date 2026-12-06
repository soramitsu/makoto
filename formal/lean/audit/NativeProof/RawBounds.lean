import audit.NativeProof.IntervalVerdict
import audit.NativeProof.MixedSourceGoal

namespace NativeProof.RawBounds
open RawGround DirectFormula IntervalArithmetic

abbrev Names := Nat → Bool
def Matches (names : Names) (env : Env) (v : Nat → Int) := ∀ i, names i = true → env i = some (.z (v i))

/-- A parsed interval expression keeps the operand IDs and an evaluation
proof about exactly the raw source term supplied by Ukehi. -/
structure Piece (names : Names) (fuel : Nat) (t : Raw) where
  scalar : Scalar
  sound : ∀ env v, Matches names env v → original fuel t env = some (.z (scalar.value v))

inductive Op where | add | sub | mul | div | mod

def Op.token : Op → Infix | .add => .add | .sub => .sub | .mul => .mul | .div => .div | .mod => .mod
def Op.make : Op → Scalar → Scalar → Scalar
  | .add => .add | .sub => .sub | .mul => .mul | .div => .div | .mod => .mod

def ofToken (k : Infix) : Option {op : Op // k = op.token} :=
  match k with
  | .add => some ⟨.add,rfl⟩ | .sub => some ⟨.sub,rfl⟩ | .mul => some ⟨.mul,rfl⟩
  | .div => some ⟨.div,rfl⟩ | .mod => some ⟨.mod,rfl⟩ | _ => none

private def binary (op : Op) (left : Piece names f a) (right : Piece names f b) :
    Piece names (f+1) (.infixOp op.token a b) where
  scalar := op.make left.scalar right.scalar
  sound := by
    intro env v reads
    change (original f a env).bind (fun x => match early op.token x with
      | some w => some w
      | none => (original f b env).bind (combine (evaluator sourceInstruction) op.token x)) = _
    rw [left.sound env v reads,right.sound env v reads]
    change combine (evaluator sourceInstruction) op.token (.z _) (.z _) = _
    rw [integer_source]
    cases op <;> rfl

def parse (names : Names) : (f : Nat) → (t : Raw) → Option (Piece names f t)
  | 0,_ => none
  | _+1,.int n =>
    if range : -(2^127) ≤ n ∧ n < 2^127 then some ⟨.literal n,by
      intro env v h
      simp only [original,walk,range,true_and,if_true,evaluator,Scalar.value]⟩ else none
  | _+1,.var i => if h : names i then some ⟨.atom i,by
      intro env v reads
      simp only [original,walk,reads i h,fromOption,evaluator,Scalar.value]⟩ else none
  | f+1,.unary .neg a => do
    let x ← parse names f a
    return ⟨.neg x.scalar,by
      intro env v reads
      change (original f a env).bind (unary (evaluator sourceInstruction) .neg) = _
      rw [x.sound env v reads]
      simp [unary,evaluator,sourceInstruction,decode,GroundValues.arith,Scalar.value]⟩
  | f+1,.infixOp k a b => do
    let ⟨op,proof⟩ ← ofToken k
    let x ← parse names f a
    let y ← parse names f b
    return proof ▸ binary op x y
  | _+1,_ => none

def token : FactOp → Infix
  | .le => .le | .lt => .lt | .ge => .ge | .gt => .gt | .equal => .eq | .unequal => .ne

def relation (k : Infix) : Option {r : FactOp // k = token r} :=
  match k with
  | .le => some ⟨.le,rfl⟩ | .lt => some ⟨.lt,rfl⟩ | .ge => some ⟨.ge,rfl⟩
  | .gt => some ⟨.gt,rfl⟩ | .eq => some ⟨.equal,rfl⟩ | .ne => some ⟨.unequal,rfl⟩ | _ => none

theorem comparison (r : FactOp) (a : Piece names f x) (b : Piece names f y)
    (env : Env) (v : Nat → Int) (bound : Matches names env v)
    (yes : r.holds (a.scalar.value v) (b.scalar.value v)) :
    original (f+1) (.infixOp (token r) x y) env = some (.p true) := by
  change (original f x env).bind (fun z => match early (token r) z with
    | some w => some w | none => (original f y env).bind (combine (evaluator sourceInstruction) (token r) z)) = _
  rw [a.sound _ _ bound,b.sound _ _ bound]
  change combine (evaluator sourceInstruction) (token r) (.z _) (.z _) = _
  rw [integer_source]
  cases r <;> simpa [token,intSource,FactOp.holds] using yes

/-- Unconditional expression bounds use the canonical unknown interval for
every unlearned variable and subterm. The caller may omit source premises. -/
def structural (names : Names) (fuel : Nat) : (t : Raw) → Option
    (PLift (∀ env v, Matches names env v → original (fuel+1) t env = some (.p true)))
  | .infixOp k a b => do
    let ⟨r,h⟩ ← relation k
    let x ← parse names fuel a
    let y ← parse names fuel b
    let bounds := infer (fun _ => unknown) (fun _ => unknown) fuel
    if ok : compareRanges (bounds x.scalar) (bounds y.scalar) r then
      return ⟨by
        intro env v matchEnv
        have contained := fun e => infer_contains (fun _ => unknown) (fun _ => unknown) v
          (fun _ => unknown_contains _) (fun _ => unknown_contains _) fuel e
        exact h ▸ comparison r x y env v matchEnv
          (compare_sound r _ _ _ _ (contained x.scalar) (contained y.scalar) ok)⟩
    else none
  | _ => none

/-- Traverse conjunctions in source order. Both successful children refer
to the same assignment and the same lexical environment. -/
def formula (names : Names) : (f : Nat) → (t : Raw) → Option
    (PLift (∀ env v, Matches names env v → original (f+1) t env = some (.p true)))
  | 0,t => structural names 0 t
  | f+1,.infixOp .and x y => do
    let left ← formula names f x
    let right ← formula names f y
    return ⟨by
      intro env v bound
      change (original (f+1) x env).bind (fun a => match early .and a with
        | some z => some z | none => (original (f+1) y env).bind (combine (evaluator sourceInstruction) .and a)) = _
      rw [left.down env v bound,right.down env v bound]
      rfl⟩
  | f+1,t => structural names (f+1) t

def integers (table : MixedDeclarations.Table) (i : Nat) : Bool :=
  (table i).any fun (_,t) => t == .int

private def assignment (table : MixedDeclarations.Table) (rho : Nat → BinderRead.Source α) (id : Nat) :=
  match table id with
  | some (p,_) => match rho p with | .num n => n | _ => 0
  | none => 0

theorem source_binding (ds : List MixedDeclarations.Decl) (count : Nat) (table : MixedDeclarations.Table)
    (init : MixedDeclarations.initialize ds count = some table) (rho : Nat → BinderRead.Source α)
    (typed : MixedDeclarations.Typed ds rho) :
    Matches (integers table) (MixedGoal.sourceEnv ds rho) (assignment table rho) := by
  intro id allowed
  rw [MixedGoal.sourceEnv_initialized _ _ _ init]
  cases cell : table id with
  | none => simp [integers,cell] at allowed
  | some slot =>
    obtain ⟨p,kind⟩ := slot
    have k : kind = .int := by simpa [integers,cell] using allowed
    subst kind
    have atPos := (MixedDeclarations.position init).mp cell
    have correct := typed p id .int atPos (by decide)
    cases h : rho p <;> simp [h,BinderRead.kind] at correct <;>
      simp [MixedScalarRaw.environment,assignment,cell,h]

def establish (ds : List MixedDeclarations.Decl) (count : Nat) (fuel : Nat) (claim : Raw) : Bool := Id.run do
  let some table := MixedDeclarations.initialize ds count | return false
  return (formula (integers table) fuel claim).isSome

theorem established (ds : List MixedDeclarations.Decl) (count fuel : Nat) (claim : Raw)
    (ok : establish ds count fuel claim = true) (rho : Nat → BinderRead.Source α)
    (typed : MixedDeclarations.Typed ds rho) : original (fuel+1) claim (MixedGoal.sourceEnv ds rho) = some (.p true) := by
  cases built : MixedDeclarations.initialize ds count with
  | none => simp [establish,built] at ok
  | some table =>
    have found : (formula (integers table) fuel claim).isSome := by simpa [establish,built] using ok
    exact ((formula (integers table) fuel claim).get found).down _ _ (source_binding _ _ _ built rho typed)

end NativeProof.RawBounds
