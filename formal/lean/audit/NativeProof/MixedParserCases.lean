import audit.NativeProof.MixedRawGoal
import audit.NativeProof.MixedGoalCases

namespace NativeProof.MixedParser.Cases
open RawGround MixedGoal

private def decls : MixedInteger.Decls
  | 0 => some (3,.int)
  | 1 => some (0,.int)
  | _ => none

private def readTerm (r : Raw) (depth := 8) : Option MixedGoal.Formula :=
  (formula depth decls r).map Subtype.val

-- The operator spelling is identical. Its operands select the typed constructor.
theorem integer_equality :
    readTerm (.infixOp .eq (.var 0) (.var 1)) =
      some (.input (.comparison .eq (.var 0) (.var 1))) := rfl

private def booleanEquality : Raw :=
  .letE 4 .boolean (.app (.const "Makoto.toBool") [.prop true])
    (.letE 5 .boolean (.unary .notB (.var 4)) (.infixOp .eq (.var 4) (.var 5)))

theorem boolean_equality :
    readTerm booleanEquality =
      some (.bind 4 (.toBool (.literal .prop true))
        (.bind 5 (.neg (.localVar .bool 4)) (.binary .eq (.localVar .bool 4) (.localVar .bool 5)))) :=
  rfl

def claim (c : Int) : Raw :=
  .infixOp .ge
    (.letE 2 .integer (.infixOp .sub (.var 0) (.var 1))
      (.infixOp .add (.infixOp .mul (.int 2) (.var 2)) (.int c))) (.int 0)

def premise : Raw := .letE 4 .proposition (.infixOp .ge (.var 0) (.var 1)) (.var 4)

private def roundTrip (r : Raw) := (readTerm r).map MixedScalarRaw.raw

theorem unchanged_inputs :
    roundTrip (claim 1) = some (claim 1) ∧
    (parsePremises 8 decls [premise, booleanEquality]).map (List.map MixedScalarRaw.raw) =
      some [premise, booleanEquality] := ⟨rfl,rfl⟩

theorem wrong_sort :
    readTerm (.unary .notP (.bool true)) = none ∧
    readTerm (.letE 4 .boolean (.bool true) (.infixOp .eq (.var 4) (.var 0))) = none :=
  ⟨rfl,rfl⟩

private def equalsTrue (operand : Raw) : Raw := .infixOp .eq operand (.bool true)

theorem wrong_builtin :
    readTerm (equalsTrue (.app (.const "toBool") [.prop true])) = none ∧
    readTerm (equalsTrue (.app (.const "Makoto.toBool") [.prop true,.prop false])) = none :=
  ⟨rfl,rfl⟩

theorem duplicate_binder :
    readTerm (.letE 4 .boolean (.bool true) (.letE 4 .proposition (.prop false) (.var 4))) = none ∧
    readTerm (.letE 4 .boolean (.bool true)
      (.infixOp .eq (.letE 4 .integer (.int 2) (.var 4)) (.int 2))) = none ∧
    readTerm (.letE 0 .proposition (.prop true) (.var 0)) = none := ⟨rfl,rfl,rfl⟩

theorem lexical_scope :
    readTerm (.letE 4 .proposition (.var 4) (.var 4)) = none ∧
    readTerm (.infixOp .and premise (.var 4)) = none := ⟨rfl,rfl⟩

theorem exhausted_depth :
    readTerm (.prop true) 0 = none ∧ readTerm (.unary .notP (.prop true)) 1 = none ∧
    readTerm (.unary .notP (.prop true)) 2 = some (.neg (.literal .prop true)) := ⟨rfl,rfl,rfl⟩

-- Observe the raw goal at the same sparse matrix and certificate boundary as
-- the typed fixture. Both declarations are i32, at positions 3 and 0.
def observe (c : Int) : Option (Nat × List (List (List Int)) × List Bool) := do
  let (w, rows) ← fromRaw 4 64 8 decls (claim c) [premise] .disabled
    ⟨fun _ => false,fun _ _ => false,fun _ => false⟩ 100
  return (w, rows.map (List.map (fun r => [r 0,r 1,r 2])),
    rows.map (fun b => Limbs.limbCertifies b (List.replicate b.length 1) w))

theorem sparse_goals :
    observe 1 = MixedGoal.Cases.observe 1 ∧ observe (-1) = MixedGoal.Cases.observe (-1) := ⟨rfl,rfl⟩

theorem refused_premise :
    fromRaw 4 64 8 decls (claim 1) [premise, .var 4] .disabled
      ⟨fun _ => false,fun _ _ => false,fun _ => false⟩ 100 = none := rfl

private def ssa : MixedInteger.Decls
  | 0 => some (2,.bool) | 1 => some (0,.prop) | 2 => some (1,.int) | _ => none

private def readSSA (r : Raw) := (formula 8 ssa r).map Subtype.val

private def ssaClaim (name : String) : Raw :=
  .infixOp .eq (.var 0) (.app (.const name) [.infixOp .and (.var 1) (.infixOp .le (.var 2) (.int 7))])

private def predicate : MixedGoal.Formula :=
  .binary .conj (.input (.global .prop 1)) (.input (.comparison .le (.var 2) (.lit 7)))

theorem ssa_spellings :
    readSSA (ssaClaim "decide") = some (.binary .eq (.input (.global .bool 0)) (.decideBool predicate)) ∧
    readSSA (ssaClaim "Makoto.toBool") = some (.binary .eq (.input (.global .bool 0)) (.toBool predicate)) ∧
    (readSSA (ssaClaim "decide")).map MixedScalarRaw.raw = some (ssaClaim "decide") ∧
    (readSSA (ssaClaim "Makoto.toBool")).map MixedScalarRaw.raw = some (ssaClaim "Makoto.toBool") :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem ssa_refuses :
    readSSA (.infixOp .eq (.var 0) (.var 1)) = none ∧
    readSSA (.unary .notP (.var 0)) = none ∧
    readSSA (.letE 0 .boolean (.bool false) (.infixOp .eq (.var 0) (.var 0))) = none ∧
    readSSA (.infixOp .ge (.var 0) (.int 0)) = none ∧
    readSSA (.infixOp .eq (.var 0) (.app (.const "decide") [.prop true,.prop true])) = none :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

end NativeProof.MixedParser.Cases
