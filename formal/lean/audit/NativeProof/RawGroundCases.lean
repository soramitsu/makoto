-- Generated from actual Ukehi syntax and Eval::run; each expected value is observed independently.
import audit.NativeProof.RawGroundReify
open NativeProof.RawGround
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
example : machine (evaluator (hostInstruction (2^64))) 14 (.prop true) (fun _ => none) = some (.p true) := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.prop false) (fun _ => none) = some (.p false) := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.bool true) (fun _ => none) = some (.b true) := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.bool false) (fun _ => none) = some (.b false) := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 .unit (fun _ => none) = some .unitValue := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.int (-72)) (fun _ => none) = some (.z (-72)) := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.nat (7)) (fun _ => none) = some (.n 7) := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 .unsupported (fun _ => none) = none := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.int (-170141183460469231731687303715884105728)) (fun _ => none) = some (.z (-170141183460469231731687303715884105728)) := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.nat (-1)) (fun _ => none) = none := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.infixOp .add (.int (-7)) (.int (3))) (fun _ => none) = some (.z (-4)) := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.infixOp .add (.prop false) (.prop true)) (fun _ => none) = none := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.infixOp .sub (.int (-7)) (.int (3))) (fun _ => none) = some (.z (-10)) := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.infixOp .sub (.prop false) (.prop true)) (fun _ => none) = none := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.infixOp .mul (.int (-7)) (.int (3))) (fun _ => none) = some (.z (-21)) := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.infixOp .mul (.prop false) (.prop true)) (fun _ => none) = none := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.infixOp .div (.int (-7)) (.int (3))) (fun _ => none) = some (.z (-3)) := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.infixOp .div (.prop false) (.prop true)) (fun _ => none) = none := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.infixOp .mod (.int (-7)) (.int (3))) (fun _ => none) = some (.z (2)) := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.infixOp .mod (.prop false) (.prop true)) (fun _ => none) = none := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.infixOp .eq (.int (-7)) (.int (3))) (fun _ => none) = some (.p false) := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.infixOp .eq (.prop false) (.prop true)) (fun _ => none) = some (.p false) := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.infixOp .ne (.int (-7)) (.int (3))) (fun _ => none) = some (.p true) := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.infixOp .ne (.prop false) (.prop true)) (fun _ => none) = some (.p true) := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.infixOp .lt (.int (-7)) (.int (3))) (fun _ => none) = some (.p true) := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.infixOp .lt (.prop false) (.prop true)) (fun _ => none) = none := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.infixOp .le (.int (-7)) (.int (3))) (fun _ => none) = some (.p true) := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.infixOp .le (.prop false) (.prop true)) (fun _ => none) = none := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.infixOp .gt (.int (-7)) (.int (3))) (fun _ => none) = some (.p false) := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.infixOp .gt (.prop false) (.prop true)) (fun _ => none) = none := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.infixOp .ge (.int (-7)) (.int (3))) (fun _ => none) = some (.p false) := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.infixOp .ge (.prop false) (.prop true)) (fun _ => none) = none := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.infixOp .and (.int (-7)) (.int (3))) (fun _ => none) = none := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.infixOp .and (.prop false) (.prop true)) (fun _ => none) = some (.p false) := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.infixOp .or (.int (-7)) (.int (3))) (fun _ => none) = none := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.infixOp .or (.prop false) (.prop true)) (fun _ => none) = some (.p true) := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.infixOp .imp (.int (-7)) (.int (3))) (fun _ => none) = none := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.infixOp .imp (.prop false) (.prop true)) (fun _ => none) = some (.p true) := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.infixOp .iff (.int (-7)) (.int (3))) (fun _ => none) = none := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.infixOp .iff (.prop false) (.prop true)) (fun _ => none) = some (.p false) := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.infixOp .add (.int (170141183460469231731687303715884105727)) (.int (1))) (fun _ => none) = none := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.unary .neg (.int (-170141183460469231731687303715884105728))) (fun _ => none) = none := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.unary .neg (.int (32))) (fun _ => none) = some (.z (-32)) := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.unary .notB (.bool false)) (fun _ => none) = some (.b true) := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.unary .notP (.prop false)) (fun _ => none) = some (.p true) := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.unary .notP (.bool false)) (fun _ => none) = none := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.infixOp .eq (.prop true) (.bool true)) (fun _ => none) = none := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.infixOp .and (.prop false) .unsupported) (fun _ => none) = some (.p false) := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.infixOp .or (.prop true) .unsupported) (fun _ => none) = some (.p true) := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.infixOp .imp (.prop false) .unsupported) (fun _ => none) = some (.p true) := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.infixOp .imp (.prop true) .unsupported) (fun _ => none) = none := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.infixOp .and (.bool false) .unsupported) (fun _ => none) = none := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.ite .ordinary (.prop true) (.int (3)) .unsupported) (fun _ => none) = some (.z (3)) := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.ite (.typed .boolean) (.prop true) (.int (4)) (.bool true)) (fun _ => none) = none := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.ite .ordinary (.bool true) (.int (1)) (.int (2))) (fun _ => none) = none := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.ite (.dependent 3) (.prop false) (.var 3) (.int (6))) (fun _ => none) = some (.z (6)) := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.ite (.typedDependent .integer 3) (.prop true) (.var 3) (.int (5))) (fun _ => none) = none := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.ite (.typedDependent .integer 3) (.prop true) (.int (15)) (.int (6))) (fun _ => none) = some (.z (15)) := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.letE 1 .integer (.int (5)) (.var 1)) (fun _ => none) = some (.z (5)) := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.letE 1 .proposition (.bool true) (.var 1)) (fun _ => none) = none := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.letE 1 .integer (.int (5)) (.letE 1 .integer (.int (8)) (.var 1))) (fun _ => none) = none := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.letE 1 .integer (.var 1) (.var 1)) (fun _ => none) = none := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.letE 1 .integer (.int (6)) (.letE 2 .integer (.var 1) (.var 2))) (fun _ => none) = some (.z (6)) := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.infixOp .add (.letE 1 .integer (.int (1)) (.var 1)) (.var 1)) (fun _ => none) = none := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.infixOp .add (.letE 1 .integer (.int (1)) (.var 1)) (.letE 1 .integer (.int (4)) (.var 1))) (fun _ => none) = some (.z (5)) := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.app (.int (3)) [(.int (1))]) (fun _ => none) = none := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.app (.const "missing") [(.int (1))]) (fun _ => none) = none := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.app (.const "Makoto.Seq.len") []) (fun _ => none) = none := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.app (.const "Int.tmod") [(.int (-5)), (.int (3))]) (fun _ => none) = some (.z (-2)) := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.app (.const "Int.tdiv") [(.int (-5)), (.int (3))]) (fun _ => none) = some (.z (-1)) := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.app (.const "decide") [(.prop true)]) (fun _ => none) = some (.b true) := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.app (.const "Makoto.toBool") [(.bool true)]) (fun _ => none) = none := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.app (.const "Makoto.pow2") [(.int (12))]) (fun _ => none) = some (.z (4096)) := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.list .integer [(.bool false)]) (fun _ => none) = none := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.list .integer []) (fun _ => none) = some (.xs []) := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.app (.const "List.replicate") [(.nat (3)), (.int (-4))]) (fun _ => none) = some (.xs [-4,-4,-4]) := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.var 1) (assign (fun _ => none) 1 (.z (-8))) = some (.z (-8)) := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.var 2) (assign (fun _ => none) 1 (.z (-8))) = none := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.letE 2 .integer (.infixOp .sub (.var 1) (.int (5))) (.var 2)) (assign (fun _ => none) 1 (.z (3))) = some (.z (-2)) := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.letE 1 .integer (.int (0)) (.var 1)) (assign (fun _ => none) 1 (.z (12))) = none := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.app (.const "Makoto.band") [(.nat (8)), (.bool true), (.int (-1)), (.int (130))]) (fun _ => none) = some (.z (-126)) := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.app (.const "Makoto.band") [(.int (8)), (.bool true), (.int (-1)), (.int (130))]) (fun _ => none) = none := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.app (.const "Makoto.band") [(.nat (65)), (.bool true), (.int (-1)), (.int (130))]) (fun _ => none) = none := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.app (.const "Makoto.bor") [(.nat (8)), (.bool true), (.int (-1)), (.int (130))]) (fun _ => none) = some (.z (-1)) := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.app (.const "Makoto.bor") [(.int (8)), (.bool true), (.int (-1)), (.int (130))]) (fun _ => none) = none := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.app (.const "Makoto.bor") [(.nat (65)), (.bool true), (.int (-1)), (.int (130))]) (fun _ => none) = none := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.app (.const "Makoto.bxor") [(.nat (8)), (.bool true), (.int (-1)), (.int (130))]) (fun _ => none) = some (.z (125)) := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.app (.const "Makoto.bxor") [(.int (8)), (.bool true), (.int (-1)), (.int (130))]) (fun _ => none) = none := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.app (.const "Makoto.bxor") [(.nat (65)), (.bool true), (.int (-1)), (.int (130))]) (fun _ => none) = none := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.letE 1 .integer (.int (7)) (.letE 4 .integer (.infixOp .sub (.var 1) (.int (2))) (.infixOp .mul (.var 4) (.var 1)))) (fun _ => none) = some (.z (35)) := by decide
set_option linter.unusedVariables false in
example : (let duplicateName : Int := (7 : Int); let inner : Int := duplicateName - (2 : Int); inner * duplicateName) = ((35 : Int)) := by first | decide | simp
example : machine (evaluator (hostInstruction (2^64))) 14 (.infixOp .eq (.letE 1 .integer (.int (5)) (.var 1)) (.int (7))) (fun _ => none) = some (.p false) := by decide
set_option linter.unusedVariables false in
example : ((let duplicateName : Int := (5 : Int); duplicateName) = (7 : Int)) = (False) := by first | decide | simp
example : machine (evaluator (hostInstruction (2^64))) 14 (.ite .ordinary (.prop false) (.int (-7)) (.int (3))) (fun _ => none) = some (.z (3)) := by decide
set_option linter.unusedVariables false in
example : (if False then (-7 : Int) else (3 : Int)) = ((3 : Int)) := by first | decide | simp
example : machine (evaluator (hostInstruction (2^64))) 14 (.ite (.dependent 5) (.prop true) (.int (5)) (.int (3))) (fun _ => none) = some (.z (5)) := by decide
set_option linter.unusedVariables false in
example : (if c1 : True then (5 : Int) else (3 : Int)) = ((5 : Int)) := by first | decide | simp
example : machine (evaluator (hostInstruction (2^64))) 14 (.ite (.typed .integer) (.prop false) (.int (7)) (.int (4))) (fun _ => none) = some (.z (4)) := by decide
set_option linter.unusedVariables false in
example : (@ite Int False (Classical.propDecidable _) (7 : Int) (4 : Int)) = ((4 : Int)) := by first | decide | simp
example : machine (evaluator (hostInstruction (2^64))) 14 (.ite (.typedDependent .integer 5) (.prop true) (.int (-1)) (.int (8))) (fun _ => none) = some (.z (-1)) := by decide
set_option linter.unusedVariables false in
example : (@dite Int True (Classical.propDecidable _) (fun c1 => (-1 : Int)) (fun c1 => (8 : Int))) = ((-1 : Int)) := by first | decide | simp
example : machine (evaluator (hostInstruction (2^64))) 14 (.app (.const "Makoto.toBool") [(.infixOp .lt (.int (-9)) (.int (-7)))]) (fun _ => none) = some (.b true) := by decide
set_option linter.unusedVariables false in
example : (Makoto.toBool ((-9 : Int) < (-7 : Int))) = (true) := by simp [Makoto.toBool]
example : machine (evaluator (hostInstruction (2^64))) 14 (.app (.const "Makoto.bxor") [(.nat (7)), (.bool true), (.int (-2)), (.int (19))]) (fun _ => none) = some (.z (-19)) := by decide
set_option linter.unusedVariables false in
example : (Makoto.bxor (7 : Nat) true (-2 : Int) (19 : Int)) = ((-19 : Int)) := by first | decide | simp
example : machine (evaluator (hostInstruction (2^64))) 14 (.unary .neg (.int (18))) (fun _ => none) = some (.z (-18)) := by decide
set_option linter.unusedVariables false in
example : (-(18 : Int)) = ((-18 : Int)) := by first | decide | simp
example : machine (evaluator (hostInstruction (2^64))) 14 (.unary .notB (.bool true)) (fun _ => none) = some (.b false) := by decide
set_option linter.unusedVariables false in
example : (!true) = (false) := by first | decide | simp
example : machine (evaluator (hostInstruction (2^64))) 14 (.app (.const "Makoto.Seq.get") [(.list .integer [(.int (-42))]), (.int (-4))]) (fun _ => none) = some (.z (0)) := by decide
set_option linter.unusedVariables false in
example : (Makoto.Seq.get ([(-42 : Int)] : List Int) (-4 : Int)) = ((0 : Int)) := by first | decide | simp
example : machine (evaluator (hostInstruction (2^64))) 14 (.app (.const "Makoto.Seq.subrange") [(.list .integer [(.int (17)), (.int (3))]), (.int (1)), (.int (9))]) (fun _ => none) = some (.xs [3]) := by decide
set_option linter.unusedVariables false in
example : (Makoto.Seq.subrange ([(17 : Int), (3 : Int)] : List Int) (1 : Int) (9 : Int)) = (([(3 : Int)] : List Int)) := by first | decide | simp
example : machine (evaluator (hostInstruction (2^64))) 14 (.app (.const "Makoto.Seq.len") [(.list .integer [(.int (2)), (.int (9))])]) (fun _ => none) = some (.z (2)) := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.app (.const "Makoto.Seq.get") [(.list .integer [(.int (2)), (.int (9))]), (.int (-1))]) (fun _ => none) = some (.z (0)) := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.app (.const "Makoto.Seq.get") [(.list .integer [(.int (2)), (.int (9))]), (.int (1))]) (fun _ => none) = some (.z (9)) := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.app (.const "Makoto.Seq.update") [(.list .integer [(.int (2)), (.int (9))]), (.int (0)), (.int (-5))]) (fun _ => none) = some (.xs [-5,9]) := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.app (.const "Makoto.Seq.update") [(.list .integer [(.int (2)), (.int (9))]), (.int (0)), (.bool true)]) (fun _ => none) = none := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.app (.const "Makoto.Seq.subrange") [(.list .integer [(.int (2)), (.int (9))]), (.int (-7)), (.int (2))]) (fun _ => none) = some (.xs [2,9]) := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.app (.const "Makoto.Seq.push") [(.list .integer [(.int (2)), (.int (9))]), (.int (7))]) (fun _ => none) = some (.xs [2,9,7]) := by decide
example : machine (evaluator (hostInstruction (2^64))) 14 (.app (.const "Makoto.Seq.concat") [(.list .integer [(.int (2)), (.int (9))]), (.list .integer [(.int (2)), (.int (9))])]) (fun _ => none) = some (.xs [2,9,2,9]) := by decide
