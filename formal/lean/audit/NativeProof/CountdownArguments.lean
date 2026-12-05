import audit.NativeProof.CountdownOccurrences

namespace NativeProof.CountdownArguments
open CountdownGuardKeys CountdownOccurrences Descent RawGround DirectFormula

inductive Step where | subtract | divide deriving DecidableEq
inductive Key where
  | symbol (s : CountdownGuardKeys.Symbol)
  | step (op : Step) (left right : Nat)
  deriving DecidableEq

def guards (ks : List Key) : Nodes :=
  ks.map fun | .symbol s => s | .step .. => .other

def Step.token : Step → Infix | .subtract => .sub | .divide => .div
def Step.base : Step → Int | .subtract => 0 | .divide => 1
def Step.minimum : Step → Int | .subtract => 1 | .divide => 2
def Step.apply : Step → Int → Int → Int | .subtract => (· - ·) | .divide => (· / ·)

private def lowerFact (types : Types) (nodes : Nodes) (formal : Nat) (threshold : Int) : Triple → Bool
  | (relation,a,b) => Id.run do
    if b != formal then return false
    let some (.literal z) := readOperand types nodes a | return false
    match relation with
    | .le | .equal => return z ≥ threshold
    | .lt => return z+1 ≥ threshold
    | _ => return false

private theorem lower_value (types : Types) (nodes : Nodes) (v : Nat → Int) (s : Nat → List Int)
    (facts : List Triple) (good : valid (CountdownGuardKeys.value types nodes v s) facts)
    (formal : Nat) (lo : Int) (found : facts.any (lowerFact types nodes formal lo) = true) :
    lo ≤ CountdownGuardKeys.value types nodes v s formal := by
  obtain ⟨⟨k,a,b⟩,inFacts,ok⟩ := List.any_eq_true.mp found
  by_cases same : b = formal
  · subst b
    cases lit : readOperand types nodes a with
    | none => simp [lowerFact,lit] at ok
    | some arg =>
      cases arg with
      | length | integer => simp [lowerFact,lit] at ok
      | literal z =>
        have sem := good k a formal inFacts
        have atLit : CountdownGuardKeys.value types nodes v s a = z := by
          simp [CountdownGuardKeys.value,lit,operandValue]
        rw [atLit] at sem
        cases k <;> simp [lowerFact,lit] at ok <;> simp [holds] at sem <;> omega
  · simp [lowerFact,same] at ok

/-- Match both source operands at the actual call key. The caller supplies the
Ukehi formal ID selected by the scalar measure and the raw argument occupying
that same parameter position. -/
def matchArgument (types : Types) (ks : List Key) (formal : Nat) (facts : List Triple) :
    Call → Raw → Option (Step × Int)
  | .scalar old next, .infixOp token (.var id) (.int n) =>
    match ks[next]? with
    | some (.step op left right) =>
      if old = left ∧ id = formal ∧ token = op.token ∧ left < next ∧ right < next ∧
          types formal = some .integer ∧ (-(2^127) ≤ n ∧ n < 2^127) ∧
          readOperand types (guards ks) left = some (.integer formal) ∧
          readOperand types (guards ks) right = some (.literal n) ∧
          op.minimum ≤ n ∧ facts.any (lowerFact types (guards ks) old op.base) = true then
        some (op,n)
      else none
    | _ => none
  | _,_ => none

private theorem raw_step (op : Step) (f : Nat) (id : Nat) (n : Int) (env : Env) (v : Int)
    (bound : env id = some (.z v)) (literal : -(2^127) ≤ n ∧ n < 2^127) :
    original (f+3) (.infixOp op.token (.var id) (.int n)) env = some (.z (op.apply v n)) := by
  change (original (f+2) (.var id) env).bind (fun u =>
    match early op.token u with
    | some q => some q
    | none => (original (f+2) (.int n) env).bind (fun y => combine (evaluator sourceInstruction) op.token u y)) = _
  have left : original (f+2) (.var id) env = some (.z v) := by
    simp [original,walk,fromOption,bound,evaluator]
  have right : original (f+2) (.int n) env = some (.z n) := by
    simp [original,walk,evaluator]
    exact literal
  rw [left,right]
  cases op <;> rfl

theorem argument_decreases (types : Types) (ks : List Key) (formal : Nat) (facts : List Triple)
    (env : Env) (v : Nat → Int) (s : Nat → List Int) (bindings : Bindings types env v s)
    (good : valid (CountdownGuardKeys.value types (guards ks) v s) facts)
    (call : Call) (arg : Raw) (op : Step) (n : Int) (f : Nat)
    (ok : matchArgument types ks formal facts call arg = some (op,n)) :
    original (f+3) arg env = some (.z (op.apply (v formal) n)) ∧
    (op.apply (v formal) n + 1).toNat < (v formal + 1).toNat := by
  cases call <;> cases arg <;> try contradiction
  case scalar.infixOp old next token a b =>
    cases a <;> try contradiction
    case var id =>
      cases b <;> try contradiction
      case int z =>
        cases atKey : ks[next]? with
        | none => simp [matchArgument,atKey] at ok
        | some x =>
          cases x with
          | symbol => simp [matchArgument,atKey] at ok
          | step k left right =>
            simp only [matchArgument,atKey] at ok
            split at ok <;> try contradiction
            rename_i bounds
            obtain ⟨rfl,rfl,rfl,_,_,kind,lit,atVar,_,size,lower⟩ := bounds
            cases ok
            have base := lower_value types (guards ks) v s facts good old op.base lower
            simp only [CountdownGuardKeys.value,atVar,Option.map_some,Option.getD_some,operandValue] at base
            refine ⟨raw_step op f id n env _ (bindings.integers id kind) lit,?_⟩
            cases op with
            | subtract => exact edge_decreases (.scalar _ _ base (by change 1 ≤ n at size; omega))
            | divide => exact edge_decreases (.quotient _ _ base size)

/-- Bind the raw recursive argument to a call reached by the original guards
in a completely consumed observation of the emitted declaration. -/
theorem replayed_argument (types : Types) (ks : List Key) (formal : Nat) (own : CountdownEmitted.Name)
    (budget : Nat) (locals : CountdownEmitted.Env) (term : CountdownEmitted.Input) (log : List Event)
    (out : (r : CountdownEmitted.Result) × Parsed types (guards ks) [] r.tree log)
    (ran : replay types (guards ks) own budget locals term log = some out)
    (bindings : Bindings types env v s) (call : Call) (facts : List Triple)
    (reached : (call,facts) ∈ active env out.2.result) (arg : Raw) (op : Step) (n : Int)
    (checked : matchArgument types ks formal facts call arg = some (op,n)) (fuel : Nat) :
    original (fuel+3) arg env = some (.z (op.apply (v formal) n)) ∧
    (op.apply (v formal) n + 1).toNat < (v formal + 1).toNat := by
  have site := replayed_call _ _ _ _ _ _ _ _ ran bindings call facts reached
  exact argument_decreases _ _ _ _ _ _ _ bindings site.2.2.2 _ _ _ _ fuel checked

end NativeProof.CountdownArguments
