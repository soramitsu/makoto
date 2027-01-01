-- Printed from source terms and the results of the bounded evaluator.
import audit.NativeProof.GroundValues

namespace NativeProof.GroundCases
theorem observed0 : (Makoto.band (0 : Nat) true (-1 : Int) (1 : Int)) = ((0 : Int)) := by decide
theorem observed1 : (Makoto.band (1 : Nat) true (1 : Int) (0 : Int)) = ((0 : Int)) := by decide
theorem observed2 : (Makoto.band (7 : Nat) false (-3 : Int) (34 : Int)) = ((32 : Int)) := by decide
theorem observed3 : (Makoto.band (8 : Nat) true (128 : Int) (0 : Int)) = ((0 : Int)) := by decide
theorem observed4 : (Makoto.band (35 : Nat) true (-3 : Int) (42 : Int)) = ((40 : Int)) := by decide
theorem observed5 : (Makoto.band (64 : Nat) false (-170141183460469231731687303715884105728 : Int) (170141183460469231731687303715884105727 : Int)) = ((0 : Int)) := by decide
theorem observed6 : (Makoto.band (64 : Nat) true (9223372036854775808 : Int) (15 : Int)) = ((0 : Int)) := by decide
theorem observed7 : (Makoto.bor (0 : Nat) true (-1 : Int) (1 : Int)) = ((0 : Int)) := by decide
theorem observed8 : (Makoto.bor (1 : Nat) true (1 : Int) (0 : Int)) = ((-1 : Int)) := by decide
theorem observed9 : (Makoto.bor (7 : Nat) false (-3 : Int) (34 : Int)) = ((127 : Int)) := by decide
theorem observed10 : (Makoto.bor (8 : Nat) true (128 : Int) (0 : Int)) = ((-128 : Int)) := by decide
theorem observed11 : (Makoto.bor (35 : Nat) true (-3 : Int) (42 : Int)) = ((-1 : Int)) := by decide
theorem observed12 : (Makoto.bor (64 : Nat) false (-170141183460469231731687303715884105728 : Int) (170141183460469231731687303715884105727 : Int)) = ((18446744073709551615 : Int)) := by decide
theorem observed13 : (Makoto.bor (64 : Nat) true (9223372036854775808 : Int) (15 : Int)) = ((-9223372036854775793 : Int)) := by decide
theorem observed14 : (Makoto.bxor (0 : Nat) true (-1 : Int) (1 : Int)) = ((0 : Int)) := by decide
theorem observed15 : (Makoto.bxor (1 : Nat) true (1 : Int) (0 : Int)) = ((-1 : Int)) := by decide
theorem observed16 : (Makoto.bxor (7 : Nat) false (-3 : Int) (34 : Int)) = ((95 : Int)) := by decide
theorem observed17 : (Makoto.bxor (8 : Nat) true (128 : Int) (0 : Int)) = ((-128 : Int)) := by decide
theorem observed18 : (Makoto.bxor (35 : Nat) true (-3 : Int) (42 : Int)) = ((-41 : Int)) := by decide
theorem observed19 : (Makoto.bxor (64 : Nat) false (-170141183460469231731687303715884105728 : Int) (170141183460469231731687303715884105727 : Int)) = ((18446744073709551615 : Int)) := by decide
theorem observed20 : (Makoto.bxor (64 : Nat) true (9223372036854775808 : Int) (15 : Int)) = ((-9223372036854775793 : Int)) := by decide
theorem observed21 : (Int.tdiv (-7 : Int) (-3 : Int)) = ((2 : Int)) := by decide
theorem observed22 : (Int.tmod (-7 : Int) (-3 : Int)) = ((-1 : Int)) := by decide
theorem observed23 : ((-7 : Int) / (-3 : Int)) = ((3 : Int)) := by decide
theorem observed24 : ((-7 : Int) % (-3 : Int)) = ((2 : Int)) := by decide
theorem observed25 : (Int.tdiv (-7 : Int) (3 : Int)) = ((-2 : Int)) := by decide
theorem observed26 : (Int.tmod (-7 : Int) (3 : Int)) = ((-1 : Int)) := by decide
theorem observed27 : ((-7 : Int) / (3 : Int)) = ((-3 : Int)) := by decide
theorem observed28 : ((-7 : Int) % (3 : Int)) = ((2 : Int)) := by decide
theorem observed29 : (Int.tdiv (7 : Int) (-3 : Int)) = ((-2 : Int)) := by decide
theorem observed30 : (Int.tmod (7 : Int) (-3 : Int)) = ((1 : Int)) := by decide
theorem observed31 : ((7 : Int) / (-3 : Int)) = ((-2 : Int)) := by decide
theorem observed32 : ((7 : Int) % (-3 : Int)) = ((1 : Int)) := by decide
theorem observed33 : (Int.tdiv (7 : Int) (0 : Int)) = ((0 : Int)) := by decide
theorem observed34 : (Int.tmod (7 : Int) (0 : Int)) = ((7 : Int)) := by decide
theorem observed35 : ((7 : Int) / (0 : Int)) = ((0 : Int)) := by decide
theorem observed36 : ((7 : Int) % (0 : Int)) = ((7 : Int)) := by decide
theorem observed37 : (Makoto.pow2 (-30 : Int)) = ((1 : Int)) := by decide
theorem observed38 : (Makoto.pow2 (0 : Int)) = ((1 : Int)) := by decide
theorem observed39 : (Makoto.pow2 (4 : Int)) = ((16 : Int)) := by decide
theorem observed40 : (Makoto.pow2 (126 : Int)) = ((85070591730234615865843651857942052864 : Int)) := by decide
theorem observed41 : (Makoto.Seq.subrange ([(7 : Int), (8 : Int), (9 : Int)] : List Int) (-9 : Int) (2 : Int)) = (([(7 : Int), (8 : Int)] : List Int)) := by decide
theorem observed42 : (Makoto.Seq.subrange ([(7 : Int), (8 : Int), (9 : Int)] : List Int) (4 : Int) (-1 : Int)) = (([] : List Int)) := by decide
theorem observed43 : (Makoto.Seq.subrange ([(7 : Int), (8 : Int), (9 : Int)] : List Int) (1 : Int) (10 : Int)) = (([(8 : Int), (9 : Int)] : List Int)) := by decide
theorem observed44 : (Makoto.Seq.subrange ([(7 : Int), (8 : Int), (9 : Int)] : List Int) (1 : Int) (1 : Int)) = (([] : List Int)) := by decide
theorem observed45 : (Makoto.Seq.get ([(7 : Int), (8 : Int), (9 : Int)] : List Int) (-9 : Int)) = ((0 : Int)) := by decide
theorem observed46 : (Makoto.Seq.update ([(7 : Int), (8 : Int), (9 : Int)] : List Int) (-9 : Int) (-8 : Int)) = (([(7 : Int), (8 : Int), (9 : Int)] : List Int)) := by decide
theorem observed47 : (Makoto.Seq.get ([(7 : Int), (8 : Int), (9 : Int)] : List Int) (0 : Int)) = ((7 : Int)) := by decide
theorem observed48 : (Makoto.Seq.update ([(7 : Int), (8 : Int), (9 : Int)] : List Int) (0 : Int) (-8 : Int)) = (([(-8 : Int), (8 : Int), (9 : Int)] : List Int)) := by decide
theorem observed49 : (Makoto.Seq.get ([(7 : Int), (8 : Int), (9 : Int)] : List Int) (2 : Int)) = ((9 : Int)) := by decide
theorem observed50 : (Makoto.Seq.update ([(7 : Int), (8 : Int), (9 : Int)] : List Int) (2 : Int) (-8 : Int)) = (([(7 : Int), (8 : Int), (-8 : Int)] : List Int)) := by decide
theorem observed51 : (Makoto.Seq.get ([(7 : Int), (8 : Int), (9 : Int)] : List Int) (3 : Int)) = ((0 : Int)) := by decide
theorem observed52 : (Makoto.Seq.update ([(7 : Int), (8 : Int), (9 : Int)] : List Int) (3 : Int) (-8 : Int)) = (([(7 : Int), (8 : Int), (9 : Int)] : List Int)) := by decide
theorem observed53 : (Makoto.Seq.get ([(7 : Int), (8 : Int), (9 : Int)] : List Int) (1267650600228229401496703205376 : Int)) = ((0 : Int)) := by decide
theorem observed54 : (Makoto.Seq.update ([(7 : Int), (8 : Int), (9 : Int)] : List Int) (1267650600228229401496703205376 : Int) (-8 : Int)) = (([(7 : Int), (8 : Int), (9 : Int)] : List Int)) := by decide
theorem observed55 : (Makoto.Seq.push ([(7 : Int), (8 : Int), (9 : Int)] : List Int) (-1 : Int)) = (([(7 : Int), (8 : Int), (9 : Int), (-1 : Int)] : List Int)) := by decide
theorem observed56 : (Makoto.Seq.concat ([(7 : Int), (8 : Int), (9 : Int)] : List Int) ([(7 : Int), (8 : Int), (9 : Int)] : List Int)) = (([(7 : Int), (8 : Int), (9 : Int), (7 : Int), (8 : Int), (9 : Int)] : List Int)) := by decide
theorem observed57 : (Makoto.Seq.len (List.replicate (0 : Nat) (-2 : Int))) = ((0 : Int)) := by rw [Makoto.Seq.len, List.length_replicate]; decide
theorem observed58 : (Makoto.Seq.get (List.replicate (0 : Nat) (-2 : Int)) (-1 : Int)) = ((0 : Int)) := by rw [←NativeProof.GroundValues.repeated_read]; decide
theorem observed59 : (Makoto.Seq.get (List.replicate (0 : Nat) (-2 : Int)) (-1 : Int)) = ((0 : Int)) := by rw [←NativeProof.GroundValues.repeated_read]; decide
theorem observed60 : (Makoto.Seq.get (List.replicate (0 : Nat) (-2 : Int)) (0 : Int)) = ((0 : Int)) := by rw [←NativeProof.GroundValues.repeated_read]; decide
theorem observed61 : (Makoto.Seq.len (List.replicate (3 : Nat) (-2 : Int))) = ((3 : Int)) := by rw [Makoto.Seq.len, List.length_replicate]; decide
theorem observed62 : (Makoto.Seq.get (List.replicate (3 : Nat) (-2 : Int)) (-1 : Int)) = ((0 : Int)) := by rw [←NativeProof.GroundValues.repeated_read]; decide
theorem observed63 : (Makoto.Seq.get (List.replicate (3 : Nat) (-2 : Int)) (2 : Int)) = ((-2 : Int)) := by rw [←NativeProof.GroundValues.repeated_read]; decide
theorem observed64 : (Makoto.Seq.get (List.replicate (3 : Nat) (-2 : Int)) (3 : Int)) = ((0 : Int)) := by rw [←NativeProof.GroundValues.repeated_read]; decide
theorem observed65 : (Makoto.Seq.len (List.replicate (4095 : Nat) (-2 : Int))) = ((4095 : Int)) := by rw [Makoto.Seq.len, List.length_replicate]; decide
theorem observed66 : (Makoto.Seq.get (List.replicate (4095 : Nat) (-2 : Int)) (-1 : Int)) = ((0 : Int)) := by rw [←NativeProof.GroundValues.repeated_read]; decide
theorem observed67 : (Makoto.Seq.get (List.replicate (4095 : Nat) (-2 : Int)) (4094 : Int)) = ((-2 : Int)) := by rw [←NativeProof.GroundValues.repeated_read]; decide
theorem observed68 : (Makoto.Seq.get (List.replicate (4095 : Nat) (-2 : Int)) (4095 : Int)) = ((0 : Int)) := by rw [←NativeProof.GroundValues.repeated_read]; decide
theorem observed69 : (Makoto.Seq.len (List.replicate (4096 : Nat) (-2 : Int))) = ((4096 : Int)) := by rw [Makoto.Seq.len, List.length_replicate]; decide
theorem observed70 : (Makoto.Seq.get (List.replicate (4096 : Nat) (-2 : Int)) (-1 : Int)) = ((0 : Int)) := by rw [←NativeProof.GroundValues.repeated_read]; decide
theorem observed71 : (Makoto.Seq.get (List.replicate (4096 : Nat) (-2 : Int)) (4095 : Int)) = ((-2 : Int)) := by rw [←NativeProof.GroundValues.repeated_read]; decide
theorem observed72 : (Makoto.Seq.get (List.replicate (4096 : Nat) (-2 : Int)) (4096 : Int)) = ((0 : Int)) := by rw [←NativeProof.GroundValues.repeated_read]; decide
theorem observed73 : (Makoto.Seq.len (List.replicate (10000 : Nat) (-2 : Int))) = ((10000 : Int)) := by rw [Makoto.Seq.len, List.length_replicate]; decide
theorem observed74 : (Makoto.Seq.get (List.replicate (10000 : Nat) (-2 : Int)) (-1 : Int)) = ((0 : Int)) := by rw [←NativeProof.GroundValues.repeated_read]; decide
theorem observed75 : (Makoto.Seq.get (List.replicate (10000 : Nat) (-2 : Int)) (9999 : Int)) = ((-2 : Int)) := by rw [←NativeProof.GroundValues.repeated_read]; decide
theorem observed76 : (Makoto.Seq.get (List.replicate (10000 : Nat) (-2 : Int)) (10000 : Int)) = ((0 : Int)) := by rw [←NativeProof.GroundValues.repeated_read]; decide
theorem observed77 : ((-3 : Int) = ((-7000000000000000000000000000000000000000000000000000000000000 : Int) / (3000000000000000000000000000000000000000000000000000000000000 : Int))) = (True) := by decide +kernel
theorem observed78 : ((-2 : Int) = ((7000000000000000000000000000000000000000000000000000000000000 : Int) / (-3000000000000000000000000000000000000000000000000000000000000 : Int))) = (True) := by decide +kernel
theorem observed79 : ((3 : Int) = ((-7000000000000000000000000000000000000000000000000000000000000 : Int) / (-3000000000000000000000000000000000000000000000000000000000000 : Int))) = (True) := by decide +kernel
theorem observed80 : ((-2 : Int) = ((-7000000000000000000000000000000000000000000000000000000000000 : Int) / (3000000000000000000000000000000000000000000000000000000000000 : Int))) = (False) := by decide +kernel
theorem observed81 : ((2000000000000000000000000000000000000000000000000000000000000 : Int) = ((-7000000000000000000000000000000000000000000000000000000000000 : Int) % (3000000000000000000000000000000000000000000000000000000000000 : Int))) = (True) := by decide +kernel
theorem observed82 : ((2000000000000000000000000000000000000000000000000000000000000 : Int) = ((-7000000000000000000000000000000000000000000000000000000000000 : Int) % (-3000000000000000000000000000000000000000000000000000000000000 : Int))) = (True) := by decide +kernel
theorem observed83 : ((-1000000000000000000000000000000000000000000000000000000000000 : Int) = ((-7000000000000000000000000000000000000000000000000000000000000 : Int) % (3000000000000000000000000000000000000000000000000000000000000 : Int))) = (False) := by decide +kernel
theorem observed84 : ((0 : Int) ≤ (1000000000000000000000000000000000000000000000000000000000007 : Int)) = (True) := by decide +kernel
theorem observed85 : ((1000000000000000000000000000000000000000000000000000000000007 : Int) = ((1000000000000000000000000000000000000000000000000000000000000 : Int) + (7 : Int))) = (True) := by decide +kernel
theorem observed86 : ((0 : Int) ≤ (1000000000000000000000000000000000000000000000000000000000000 : Int)) = (True) := by decide +kernel
theorem observed87 : (¬((1000000000000000000000000000000000000000000000000000000000000 : Int) = ((1000000000000000000000000000000000000000000000000000000000000 : Int) + (7 : Int)))) = (True) := by decide +kernel
theorem observed88 : ((-1000000000000000000000000000000000000000000000000000000000007 : Int) = ((-7 : Int) - (1000000000000000000000000000000000000000000000000000000000000 : Int))) = (True) := by decide +kernel
theorem observed89 : ((1000000000000000000000000000000000000000000000000000000000007 : Int) = ((-7 : Int) - (1000000000000000000000000000000000000000000000000000000000000 : Int))) = (False) := by decide +kernel
theorem observed90 : ((-3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : Int) = ((1000000000000000000000000000000000000000000000000000000000000 : Int) * (-3000000000000000000000000000000000000000000000000000000000000 : Int))) = (True) := by decide +kernel
theorem observed91 : ((((-1000000000000000000000000000000000000000000000000000000000000 : Int) ≤ (-1000000000000000000000000000000000000000000000000000000000000 : Int)) ∧ ((-1000000000000000000000000000000000000000000000000000000000000 : Int) ≤ (1000000000000000000000000000000000000000000000000000000000000 : Int))) ∧ (((-1000000000000000000000000000000000000000000000000000000000000 : Int) = (-1000000000000000000000000000000000000000000000000000000000000 : Int)) ∨ ((-1000000000000000000000000000000000000000000000000000000000000 : Int) = (1000000000000000000000000000000000000000000000000000000000000 : Int)))) = (True) := by decide +kernel
theorem observed92 : (¬((((1000000000000000000000000000000000000000000000000000000000000 : Int) ≤ (-1000000000000000000000000000000000000000000000000000000000000 : Int)) ∧ ((1000000000000000000000000000000000000000000000000000000000000 : Int) ≤ (1000000000000000000000000000000000000000000000000000000000000 : Int))) ∧ (((1000000000000000000000000000000000000000000000000000000000000 : Int) = (-1000000000000000000000000000000000000000000000000000000000000 : Int)) ∨ ((1000000000000000000000000000000000000000000000000000000000000 : Int) = (1000000000000000000000000000000000000000000000000000000000000 : Int))))) = (True) := by decide +kernel
theorem observed93 : (((((0 : Int) > (-1000000000000000000000000000000000000000000000000000000000000 : Int)) ∧ ((0 : Int) ≥ (-1000000000000000000000000000000000000000000000000000000000000 : Int))) ∧ ((0 : Int) < (1000000000000000000000000000000000000000000000000000000000000 : Int))) ∧ ((0 : Int) ≠ (1000000000000000000000000000000000000000000000000000000000000 : Int))) = (True) := by decide +kernel
theorem observed94 : (¬(((((1000000000000000000000000000000000000000000000000000000000000 : Int) > (-1000000000000000000000000000000000000000000000000000000000000 : Int)) ∧ ((1000000000000000000000000000000000000000000000000000000000000 : Int) ≥ (-1000000000000000000000000000000000000000000000000000000000000 : Int))) ∧ ((1000000000000000000000000000000000000000000000000000000000000 : Int) < (1000000000000000000000000000000000000000000000000000000000000 : Int))) ∧ ((1000000000000000000000000000000000000000000000000000000000000 : Int) ≠ (1000000000000000000000000000000000000000000000000000000000000 : Int)))) = (True) := by decide +kernel
theorem observed95 : ((-1000000000000000000000000000000000000000000000000000000000000 : Int) = (if (-1000000000000000000000000000000000000000000000000000000000000 : Int) < (1000000000000000000000000000000000000000000000000000000000000 : Int) then (-1000000000000000000000000000000000000000000000000000000000000 : Int) else (1000000000000000000000000000000000000000000000000000000000000 : Int))) = (True) := by decide +kernel
theorem observed96 : (¬((1000000000000000000000000000000000000000000000000000000000000 : Int) = (if (1000000000000000000000000000000000000000000000000000000000000 : Int) < (3 : Int) then (1000000000000000000000000000000000000000000000000000000000000 : Int) else (3 : Int)))) = (True) := by decide +kernel
end NativeProof.GroundCases
