import audit.NativeProof.DirectFormula
import audit.NativeProof.RawGroundScope

namespace NativeProof.DirectFormula
open RawGround

def fromInfix : Infix → Option Operator
  | .and => some .conj | .or => some .disj | .iff => some .iff
  | .imp => some .imp | .eq => some .eq | .ne => some .ne | _ => none

def ofSort : SortTag → Bool → V | .prop,b => .p b | .bool,b => .b b

/-- Recognize the fragment in Ukehi's tagged raw syntax, rejecting an
unbound or wrong-sort leaf and any unrecognized constructor or arity. -/
def reify (tags : Nat → Option SortTag) : Nat → (tag : SortTag) → Raw → Option (Term tag)
  | 0, _, _ => none
  | _+1, tag, .var i => if tags i = some tag then some (.var tag i) else none
  | _+1, .prop, .prop b => some (.lit .prop b)
  | _+1, .bool, .bool b => some (.lit .bool b)
  | f+1, .prop, .unary .notP p => (reify tags f .prop p).map Term.neg
  | f+1, .bool, .unary .notB p => (reify tags f .bool p).map Term.neg
  | f+1, .prop, .infixOp k p q => do
    let op ← fromInfix k
    let x ← reify tags f op.input p
    let y ← reify tags f op.input q
    return .binary op x y
  | f+1, .bool, .app (.const name) [p] =>
    if name = "decide" ∨ name = "Makoto.toBool" then (reify tags f .prop p).map Term.toBool else none
  | _+1, _, _ => none

abbrev original := walk lexical (evaluator sourceInstruction)

private theorem raw_binary (op : Operator) (k : Infix) (selected : fromInfix k = some op)
    (p q : Raw) (rho : Env) (fuel : Nat) (a b : Bool)
    (left : original fuel p rho = some (ofSort op.input a))
    (right : original fuel q rho = some (ofSort op.input b)) :
    original (fuel+1) (.infixOp k p q) rho = some (.p (interpretation op a b)) := by
  change (original fuel p rho).bind (fun u =>
    match early k u with
    | some v => some v
    | none => (original fuel q rho).bind (fun v => combine (evaluator sourceInstruction) k u v)) = _
  rw [left,right]
  cases k <;> simp [fromInfix] at selected <;> subst op
  all_goals cases a <;> cases b <;> rfl

theorem reified_source (tags : Nat → Option SortTag) (env : SortTag → Nat → Bool) (rho : Env)
    (bindings : ∀ i tag, tags i = some tag → rho i = some (ofSort tag (env tag i)))
    (f : Nat) (tag : SortTag) (raw : Raw) (e : Term tag) (done : reify tags f tag raw = some e) :
    original f raw rho = some (ofSort tag (source env e)) := by
  induction f generalizing tag raw e with
  | zero => simp [reify] at done
  | succ f ih =>
    cases raw with
    | var i =>
      cases tag <;> simp only [reify] at done <;> split at done
      all_goals first | contradiction | (cases done; simp [original,walk,fromOption,evaluator,bindings _ _ (by assumption),source])
    | prop b | bool b =>
      cases tag <;> simp [reify] at done <;> subst e <;> rfl
    | unary k p =>
      cases tag <;> cases k <;> simp [reify] at done
      all_goals obtain ⟨e₁,h,rfl⟩ := done
      all_goals have v := ih _ _ _ h
      all_goals change (evaluator sourceInstruction).bind (original f p rho) _ = _
      all_goals rw [v]; rfl
    | infixOp k p q =>
      cases tag with
      | bool => simp [reify] at done
      | prop =>
        simp only [reify, bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at done
        obtain ⟨op,h,x,hx,y,hy,rfl⟩ := done
        exact raw_binary op k h p q rho f _ _ (ih _ _ _ hx) (ih _ _ _ hy)
    | app fn xs =>
      cases tag with
      | prop => simp [reify] at done
      | bool =>
        cases fn <;> try (simp [reify] at done)
        case const name =>
          cases xs with
          | nil => simp [reify] at done
          | cons p rest =>
            cases rest with
            | cons => simp [reify] at done
            | nil =>
              simp only [reify] at done
              split at done
              next allowed =>
                obtain ⟨x,h,rfl⟩ := Option.map_eq_some_iff.mp done
                have v := ih _ _ _ h
                rcases allowed with rfl | rfl <;>
                  simp only [original,walk,visitArgs,evaluator,Option.bind_some] at * <;>
                  rw [v] <;> rfl
              next => contradiction
    | int | nat | unit | const | list | letE | ite | unsupported =>
      cases tag <;> simp [reify] at done

/-- A raw typed term accepted by the logical visitor has the same value at
its output graph ID under Ukehi's lexical source interpretation. -/
theorem raw_root [DecidableEq A] (atom : A → Bool) (tags : Nat → Option SortTag)
    (env : SortTag → Nat → Bool) (rho : Env) (ports : SortTag → Nat → Option Nat)
    (bindings : ∀ i tag, tags i = some tag → rho i = some (ofSort tag (env tag i)))
    (s out : StructuralIntern.Arena A) (m : Nat → Bool) (wf : StructuralIntern.WellFormed s)
    (good : ScalarConstruction.Good atom m s.nodes)
    (bound : ∀ t k i, ports t k = some i → i < s.nodes.length ∧ m i = env t k)
    (fuel : Nat) (tag : SortTag) (raw : Raw) (e : Term tag) (id : Nat)
    (parsed : reify tags fuel tag raw = some e) (done : lower (cached ports) e s = some (out,id)) :
    ∃ next, StructuralIntern.WellFormed out ∧ ScalarConstruction.Good atom next out.nodes ∧
      ScalarConstruction.Extends m next s.nodes.length out.nodes.length ∧ id < out.nodes.length ∧
      original fuel raw rho = some (ofSort tag (next id)) := by
  obtain ⟨formed,next,valid,preserved,hi,val⟩ := cached_result atom env ports e s out id m wf good bound done
  exact ⟨next,formed,valid,preserved,hi,by rw [val]; exact reified_source tags env rho bindings fuel tag raw e parsed⟩

end NativeProof.DirectFormula
