import audit.NativeProof.DescentWalk
import audit.NativeProof.DirectFormulaRaw
import audit.NativeProof.RawGroundInfix

namespace NativeProof.CountdownGuardKeys
open Descent RawGround DirectFormula

/-- Projection of the Rust symbol vector. Unsupported symbols keep their
slots so all retained indices address the original vector. -/
inductive Symbol where
  | var (binder : Nat) | integer (z : Int) | length (base : Nat)
  | compare (op : Relation) (left right : Nat)
  | neg (guard : Nat) | both (left right : Nat) | other
  deriving DecidableEq

inductive Operand where
  | literal (z : Int) | integer (binder : Nat) | length (binder : Nat)
  deriving DecidableEq

abbrev Types := Nat → Option RawGround.Kind
abbrev Nodes := List Symbol

def readOperand (types : Types) (nodes : Nodes) (key : Nat) : Option Operand := do
  match ← nodes[key]? with
  | .integer z => if -(2^127) ≤ z ∧ z < 2^127 then return .literal z else none
  | .var id => if types id = some .integer then return .integer id else none
  | .length base =>
    let .var id ← nodes[base]? | none
    if types id = some .integers then return .length id else none
  | _ => none

def operandTerm : Operand → Raw
  | .literal z => .int z | .integer b => .var b
  | .length b => .app (.const "Makoto.Seq.len") [.var b]

def parseOperand : Raw → Option Operand
  | .int z => some (.literal z) | .var b => some (.integer b)
  | .app (.const "Makoto.Seq.len") [.var b] => some (.length b)
  | _ => none

theorem operand_roundtrip (t : Raw) (out : Operand) (ok : parseOperand t = some out) :
    operandTerm out = t := by
  unfold parseOperand at ok
  split at ok <;> cases ok <;> rfl

def opToken : Relation → Infix
  | .le => .le | .lt => .lt | .ge => .ge | .gt => .gt | .equal => .eq | .unequal => .ne

/-- Match an emitted condition and a key returned by the descent walk.
Both children must match at their original ordered indices. -/
def matchGuard (types : Types) (nodes : Nodes) : Nat → Nat → Raw → Option GuardKey
  | 0,_,_ => none
  | fuel+1,key,t => do
    match ← nodes[key]?, t with
    | .compare op i j, .infixOp tag a b =>
      guard (tag = opToken op)
      let x ← readOperand types nodes i
      let y ← readOperand types nodes j
      guard (parseOperand a = some x ∧ parseOperand b = some y)
      return .compare op i j
    | .neg k, .unary .notP x => return .neg (← matchGuard types nodes fuel k x)
    | .both i j, .infixOp .and a b =>
      let x ← matchGuard types nodes fuel i a
      let y ← matchGuard types nodes fuel j b
      return .both x y
    | _,_ => none

def operandValue (v : Nat → Int) (s : Nat → List Int) : Operand → Int
  | .literal z => z | .integer b => v b | .length b => Makoto.Seq.len (s b)

def value (types : Types) (nodes : Nodes) (v : Nat → Int) (s : Nat → List Int) (key : Nat) : Int :=
  ((readOperand types nodes key).map (operandValue v s)).getD 0

structure Bindings (types : Types) (env : Env) (v : Nat → Int) (s : Nat → List Int) : Prop where
  integers : ∀ i, types i = some .integer → env i = some (.z (v i))
  lists : ∀ i, types i = some .integers → env i = some (.xs (s i))

private theorem operand_source {env : Env} (bound : Bindings types env v s)
    (found : readOperand types nodes k = some x) (f : Nat) :
    original (f+2) (operandTerm x) env = some (.z (value types nodes v s k)) := by
  simp only [value,found,Option.map_some,Option.getD_some]
  cases h : nodes[k]? with
  | none => simp [readOperand,h] at found
  | some symbol =>
    cases symbol with
    | var i =>
      by_cases ht : types i = some .integer <;> simp [readOperand,h,ht] at found
      subst x
      simp [operandTerm,original,walk,fromOption,evaluator,bound.integers i ht,operandValue]
    | integer n =>
      simp [readOperand,h] at found
      obtain ⟨hn,rfl⟩ := found
      simp [operandTerm,original,walk,hn,evaluator,operandValue]
    | length base =>
      cases hb : nodes[base]? with
      | none => simp [readOperand,h,hb] at found
      | some n =>
        cases n <;> simp [readOperand,h,hb] at found
        case var i =>
          obtain ⟨ht,rfl⟩ := found
          simp [operandTerm,original,walk,fromOption,visitArgs,evaluator,bound.lists i ht,
            builtin,decode,sourceInstruction,operandValue]
    | compare | both | other | neg => simp [readOperand,h] at found

private instance (op : Relation) (x y : Int) : Decidable (holds op x y) := by
  cases op <;> unfold holds <;> infer_instance

/-- Boolean evaluation of the three recognized guard forms. The matcher
only returns a key for a recognized proposition. -/
def test (v : Nat → Int) : GuardKey → Bool
  | .compare op a b => decide (holds op (v a) (v b))
  | .neg p => !test v p | .both a b => test v a && test v b
  | .other _ => false

private theorem comparison (op : Relation) (f : Nat) (left right : Raw) (env : Env) (a b : Int)
    (l : original f left env = some (.z a)) (r : original f right env = some (.z b)) :
    original (f+1) (.infixOp (opToken op) left right) env = some (.p (decide (holds op a b))) := by
  change (original f left env).bind (fun u => match early (opToken op) u with
    | some v => some v | none => (original f right env).bind (combine (evaluator sourceInstruction) (opToken op) u)) = _
  rw [l,r]
  change combine (evaluator sourceInstruction) (opToken op) (.z a) (.z b) = _
  rw [integer_source]
  cases op <;> rfl

/-- A match produces both the signed-path truth on the original raw
condition and the meaning of the exact keys inspected by assume. -/
theorem source_guard (types : Types) (nodes : Nodes) (f k : Nat) (t : Raw) (g : GuardKey)
    (env : Env) (v : Nat → Int) (s : Nat → List Int) (bound : Bindings types env v s)
    (ok : matchGuard types nodes f k t = some g) :
    original (f+2) t env = some (.p (test (value types nodes v s) g)) ∧
    ((g.interpret (value types nodes v s)).meaning ↔ test (value types nodes v s) g = true) := by
  induction f generalizing k t g with
  | zero => simp [matchGuard] at ok
  | succ f ih =>
    unfold matchGuard at ok
    generalize nodeEq : nodes[k]? = node at ok
    cases node with
    | none => contradiction
    | some symbol =>
      simp only [bind,Option.bind_some] at ok
      split at ok <;> try contradiction
      next op i j tag a b =>
        simp only [guard,Option.bind_eq_some_iff] at ok
        split at ok
        case isFalse => simp [failure] at ok
        next eq =>
          obtain ⟨_,_,x,l,y,r,rest⟩ := ok
          split at rest
          case isFalse => simp [failure] at rest
          next pair =>
            obtain ⟨_,_,ret⟩ := rest
            cases ret
            obtain ⟨ha,hb⟩ := pair
            rw [← operand_roundtrip _ _ ha,← operand_roundtrip _ _ hb,eq]
            exact ⟨comparison op (f+2) _ _ env _ _ (operand_source bound l f) (operand_source bound r f),
              by simp [GuardKey.interpret,Guard.meaning,test]⟩
      next i a =>
        obtain ⟨child,h,ret⟩ := Option.bind_eq_some_iff.mp ok
        cases ret
        obtain ⟨l,m⟩ := ih _ _ _ h
        constructor
        · change (original (f+2) a env).bind _ = _
          rw [l]; rfl
        · simpa [test,GuardKey.interpret,Guard.meaning] using not_congr m
      next i j a b =>
        simp only [Option.bind_eq_some_iff] at ok
        obtain ⟨x,hx,y,hy,ret⟩ := ok
        cases ret
        obtain ⟨l,m⟩ := ih _ _ _ hx
        obtain ⟨r,n⟩ := ih _ _ _ hy
        constructor
        · change (original (f+2) a env).bind (fun u => match early .and u with
            | some z => some z | none => (original (f+2) b env).bind (combine (evaluator sourceInstruction) .and u)) = _
          rw [l,r]
          simp only [test]
          cases test (value types nodes v s) x <;> cases test (value types nodes v s) y <;> rfl
        · simpa [test,GuardKey.interpret,Guard.meaning] using and_congr m n

theorem scoped_facts (types : Types) (nodes : Nodes) (f k : Nat) (t : Raw) (g : GuardKey)
    (env : Env) (v : Nat → Int) (s : Nat → List Int) (bound : Bindings types env v s)
    (ok : matchGuard types nodes f k t = some g) (polarity : Bool)
    (taken : original (f+2) t env = some (.p polarity)) :
    ∀ fact ∈ guardFacts g polarity, fact.valid (value types nodes v s) := by
  obtain ⟨source,means⟩ := source_guard _ _ _ _ _ _ _ _ _ bound ok
  rw [source] at taken
  cases taken
  apply guardFacts_sound
  cases h : test (value types nodes v s) g <;> simp_all [hasTruth]

abbrev Triple := Relation × Nat × Nat

def triples (fs : List IndexedFact) : List Triple := fs.map fun x => (x.relation,x.left,x.right)

structure Observation where
  nodes : Nodes
  root : Nat
  term : Raw
  positive : List Triple
  negative : List Triple

/-- Compare the successful Rust walk and both assume calls, including the
order and original operand indices of each normalized fact. -/
def agrees (types : Types) (o : Observation) : Bool :=
  match matchGuard types o.nodes o.nodes.length o.root o.term with
  | none => false
  | some g => o.positive == triples (guardFacts g true) && o.negative == triples (guardFacts g false)

theorem observed_facts (types : Types) (o : Observation) (env : Env) (v : Nat → Int)
    (s : Nat → List Int) (bound : Bindings types env v s) (ok : agrees types o = true) (p : Bool)
    (taken : original (o.nodes.length+2) o.term env = some (.p p)) :
    ∀ (r : Relation) (a b : Nat), (r,a,b) ∈ (if p then o.positive else o.negative) →
      holds r (value types o.nodes v s a) (value types o.nodes v s b) := by
  cases linked : matchGuard types o.nodes o.nodes.length o.root o.term with
  | none => simp [agrees,linked] at ok
  | some g =>
    simp [agrees,linked] at ok
    have member : (if p then o.positive else o.negative) = triples (guardFacts g p) := by
      cases p <;> simp [ok.1,ok.2]
    intro r a b h
    rw [member] at h
    obtain ⟨fact,inside,ident⟩ := List.mem_map.mp h
    change (fact.relation,fact.left,fact.right) = (r,a,b) at ident
    simp only [Prod.mk.injEq] at ident
    obtain ⟨rfl,rfl,rfl⟩ := ident
    exact scoped_facts _ _ _ _ _ g _ _ _ bound linked p taken fact inside

private def sampleTypes : Types
  | 2 => some .integer | 5 => some .integers | _ => none

/-- A length of the wrong carrier, swapped endpoints, an unrecognized node, an
unrepresentable literal or a different sequence head cannot justify facts. -/
theorem refusal_controls :
    (matchGuard sampleTypes [.var 2,.length 0,.integer 0,.compare .lt 2 1] 1 3
      (.infixOp .lt (.int 0) (.app (.const "Makoto.Seq.len") [.var 2]))).isNone ∧
    (matchGuard sampleTypes [.var 2,.integer 0,.compare .lt 0 1] 1 2
      (.infixOp .lt (.int 0) (.var 2))).isNone ∧
    (matchGuard sampleTypes [.other,.integer 0,.compare .lt 0 1] 1 2
      (.infixOp .lt (.var 2) (.int 0))).isNone ∧
    (matchGuard sampleTypes [.integer (2^127),.var 2,.compare .lt 0 1] 1 2
      (.infixOp .lt (.int (2^127)) (.var 2))).isNone ∧
    (matchGuard sampleTypes [.var 5,.length 0,.integer 0,.compare .lt 2 1] 1 3
      (.infixOp .lt (.int 0) (.app (.const "Other.len") [.var 5]))).isNone := by decide

end NativeProof.CountdownGuardKeys
