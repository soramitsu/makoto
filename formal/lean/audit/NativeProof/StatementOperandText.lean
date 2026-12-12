import Lean
import audit.NativeProof.StatementOperandTextSource
import audit.NativeProof.StatementOperandRules
import audit.NativeProof.StatementCarriers

namespace NativeProof.StatementOperandText

open Lean StatementPrinter StatementOperandRules StatementOperandTextSource StatementCarrierSource

private def wrapped (o : Output) := StatementOperandSource.wrap o.atomic o.nameLike o.text

/-- Exact writes of the extracted Rust term arms. A derivation supplies the rendering
fuel, successful bound-variable lookup, and canonical spelling of numeric inputs. -/
inductive Prints (scope : List (Nat × String)) : Nat → Json → Output → Prop where
  | var {id : Nat} (found : lookup scope.reverse id = some name) :
    Prints scope (d+1) (.arr #[.str "Var", toJson id]) ⟨name,true,true⟩
  | const (name : String) :
    Prints scope (d+1) (.arr #[.str "Const",.str name]) ⟨name,true,true⟩
  | ctor (m t v : String) :
    Prints scope (d+1) (.arr #[.str "Ctor",.str m,.str t,.str v]) ⟨textCtor m t v,true,true⟩
  | spec (m name : String) :
    Prints scope (d+1) (.arr #[.str "SpecFn",.str m,.str name]) ⟨textSpecFn m name,true,true⟩
  | numInt (parsed : n.toInt? = some z) (canon : toString z = n) :
    Prints scope (d+1) (.arr #[.str "Int",.str n]) ⟨textInt n,true,false⟩
  | numNat (parsed : n.toInt? = some z) (canon : toString z = n) :
    Prints scope (d+1) (.arr #[.str "Nat",.str n]) ⟨textNat n,true,false⟩
  | hole : Prints scope (d+1) (.arr #[.str "Hole"]) ⟨textHole,true,false⟩
  | propTrue : Prints scope (d+1) (.arr #[.str "True"]) ⟨textTrue,true,false⟩
  | propFalse : Prints scope (d+1) (.arr #[.str "False"]) ⟨textFalse,true,false⟩
  | boolTrue : Prints scope (d+1) (.arr #[.str "BTrue"]) ⟨textBTrue,true,false⟩
  | boolFalse : Prints scope (d+1) (.arr #[.str "BFalse"]) ⟨textBFalse,true,false⟩
  | unit : Prints scope (d+1) (.arr #[.str "Unit"]) ⟨textUnit,true,false⟩
  | ty (c : Ty) (enough : StatementCarriers.height c ≤ d+1) :
    Prints scope (d+1) (.arr #[.str "Type",StatementCarriers.raw c]) ⟨render c,atomic c,false⟩
  | neg (child : Prints scope d e v) :
    Prints scope (d+1) (.arr #[.str "Neg",e]) ⟨textNeg (wrapped v),false,false⟩
  | not (child : Prints scope d e v) :
    Prints scope (d+1) (.arr #[.str "Not",e]) ⟨textNot (wrapped v),false,false⟩
  | bNot (child : Prints scope d e v) :
    Prints scope (d+1) (.arr #[.str "BNot",e]) ⟨textBNot (wrapped v),false,false⟩
  | proj (f : String) (child : Prints scope d e v) :
    Prints scope (d+1) (.arr #[.str "Proj",e,.str f]) ⟨textProj (wrapped v) f,v.nameLike,v.nameLike⟩
  | infixOp (op : Operator) (lhs : Prints scope d a l) (rhs : Prints scope d b r) :
    Prints scope (d+1) (.arr #[.str "Infix",.str (operatorTag op),a,b])
      ⟨textInfix (operator op) (wrapped l) (wrapped r),false,false⟩

open Elab Tactic Meta in
local elab "term_return" : tactic => withMainContext do
  let goal ← getMainGoal
  let some (_,lhs,rhs) := (← whnf (← goal.getType)).eq? | throwError "expected a printing equation"
  replaceMainGoal [← goal.replaceTargetDefEq (← mkEq (← withTransparency .all <| whnf lhs) rhs)]

theorem lookup_agrees (scope : List (Nat × String)) (id : Nat) :
    lookup scope.reverse id = (resolve scope id).map Prod.snd := by
  simp [lookup, resolve]

/-- The observer carries the unescaped Core name. The lifted Rust branch
and the independent printer agree on the emitted identifier for every
input, including a type argument after an ordinary identifier. -/
theorem spec_agrees (s : State) (d : Nat) (m name : String) :
    (printerTerm (d+1) (.arr #[.str "SpecFn",.str m,.str name])).run s =
      .ok (⟨textSpecFn m name,true,true⟩,s) := by
  rfl

/-- Every represented term is rendered exactly as in the lifted Rust clauses, and
the name counters and scope are preserved throughout the recursive fragment. -/
theorem prints_agrees (s : State) (d : Nat) (j : Json) (o : Output) (source : Prints s.scope d j o) :
    (printerTerm d j).run s = .ok (o,s) := by
  induction source with
  | var found =>
    rw [lookup_agrees] at found
    term_return
    rename_i name depth ident
    cases eq : resolve s.scope ident with
    | none => simp [eq] at found
    | some pair =>
      obtain ⟨_,actual⟩ := pair
      simp [eq] at found
      subst name
      rfl
  | spec m name => exact spec_agrees s _ m name
  | const | ctor | hole | propTrue | propFalse | boolTrue | boolFalse | unit => rfl
  | numInt parsed canon | numNat parsed canon =>
    term_return
    rw [parsed]
    simp [canon]
    apply congrArg (fun str => Except.ok ((⟨str,true,false⟩ : Output),s))
    first | unfold textInt | unfold textNat
    simp [String.append_assoc]
  | ty c enough => exact StatementCarriers.carrier_agrees c _ enough s
  | neg _ ih | not _ ih | bNot _ ih | proj _ _ ih =>
    change ((printerTerm _ _).run s >>= _) = _
    rw [ih]
    rfl
  | infixOp op _ _ ihl ihr =>
    term_return
    rw [StatementCarriers.operator_agrees]
    change ((printerTerm _ _).run s >>= _) = _
    rw [ihl]
    change ((printerTerm _ _).run s >>= _) = _
    rw [ihr]
    rfl

example : lookup [(1,"outer"),(1,"inner")] 1 = some "inner" := rfl
#guard textSpecFn "m" "f" = "MakotoPkg.m_m.sf_f"
#guard specSpelling "view" = "view"
#guard specSpelling "main::S::view" = "06d61696e3a3a533a3a76696577"
#guard specSpelling "main::S<u8>::view" = "06d61696e3a3a533c75383e3a3a76696577"
#guard specSpelling "f<u8>" = "0663c75383e"
#guard specSpelling "<R as m::T>::f" = "03c52206173206d3a3a543e3a3a66"
-- Encoding uses the original UTF-8 bytes. This exercises the helper
-- independently of the separate validation of Core identifiers.
#guard specSpelling "f<水>" = "0663ce6b0b43e"
example : ((printerTerm 1 (.arr #[.str "Var",toJson 1])).run {}).isOk = false := rfl
theorem noncanonical_nat (fuel : Nat) (s : State) (n : String) (z : Int)
    (parsed : n.toInt? = some z) (distinct : toString z ≠ n) :
    (printerTerm (fuel+1) (.arr #[.str "Nat",.str n])).run s = .error "invalid Ukehi decimal spelling" := by
  term_return
  rw [parsed]
  have different : z.repr ≠ n := distinct
  simp [different]
  rfl
example : ((printerTerm 1 (.arr #[.str "Neg",.arr #[.str "True"]])).run {}).isOk = false := rfl

end NativeProof.StatementOperandText
