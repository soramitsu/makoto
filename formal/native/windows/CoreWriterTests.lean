import WriterRefinement

namespace Windows.Writer.Tests

-- An empty function table cannot be validated even for empty output.
example (pe : Option Image) (rows : List (List Nat)) :
    ¬Validated (20,0x7d5d5b3a22736e66222c303a227972746e65227b) pe rows := by
  intro valid
  obtain ⟨_, _, _, encoded, decoded⟩ := valid.admitted
  have canonical : CoreBytes.encode 3 (.obj [("entry", .nat 0), ("fns", .arr [])]) =
      some (20,0x7d5d5b3a22736e66222c303a227972746e65227b) := by decide +kernel
  cases CoreBytes.encode_injective canonical encoded
  contradiction

private def entry (body : List Stmt) : Program := ⟨[some ⟨2, body⟩], 0⟩

private def printOp (op : Op) (ty : Ty) (a b : Int) : Program :=
  entry [.bind 0 (.binary op ty (.num a) (.num b)), .print .signed (.copy 0), .ret .unit]

-- Signed division rounds toward zero and the remainder follows the dividend.
example : evaluate (printOp .div (.i 32) (-7) 2) = some ([45,51], 0) := by decide +kernel
example : evaluate (printOp .rem (.i 32) (-7) 2) = some ([45,49], 0) := by decide +kernel
example : evaluate (printOp .rem (.i 32) 7 (-2)) = some ([49], 0) := by decide +kernel
example : evaluate (printOp .div (.i 32) 7 0) = none := by decide +kernel
example : evaluate (printOp .div (.i 32) (-2147483648) (-1)) = none := by decide +kernel
example : evaluate (printOp .rem (.i 32) (-2147483648) (-1)) = none := by decide +kernel
example : evaluate (printOp .shl (.u 16) 1 16) = none := by decide +kernel
example : evaluate (printOp .shl (.u 16) 32768 1) = none := by decide +kernel
example : evaluate (printOp .sub (.u 64) 0 1) = none := by decide +kernel
example : evaluate (entry [.bind 0 (.cast (.u 8) (.num 256)), .ret .unit]) = none := by decide +kernel

-- A return exits the function immediately. A loop without a return must
-- pass through its head again, and exhaustion cannot establish a result.
example : evaluate (entry [.loop [] (.flag true) [.ret (.num 1)], .ret .unit]) =
    some ([], 1) := by decide +kernel
example : evaluate (entry [.loop [] (.flag true) [], .ret .unit]) 8 = none := by decide +kernel

private def writeThrough (arg : Arg) : Program :=
  ⟨[some ⟨2, [.bind 0 (.array [.num 65]), .call none 1 [arg],
     .check 1 0 (.num 0), .bind 0 (.load 0 (some 1)), .ret (.copy 0)]⟩,
    some ⟨2, [.check 1 0 (.num 0), .assign 0 (some 1) (.num 66), .ret .unit]⟩], 0⟩

example : evaluate (writeThrough (.mut 0)) = some ([], 66) := by decide +kernel
example : evaluate (writeThrough (.value (.copy 0))) = some ([], 65) := by decide +kernel

-- A restored mutable parameter cannot also give the result of a value
-- argument by choosing a different evaluation depth.
example : ¬Returns (writeThrough (.mut 0)) [] 65 := by
  have ok : Returns (writeThrough (.mut 0)) [] 66 := ⟨512, by decide +kernel⟩
  intro bad
  exact (by decide : 66 ≠ 65) (ok.unique bad).2

-- Neither a nested call nor its continuation can replace earlier output.
example (p : Program) (fuel : Nat) (rest : List Stmt) (f after : Frame) (v : Value)
    (dst : Option Nat) (callee : Nat) (args : List Arg) (tail : List Nat) :
    execute p fuel (.call dst callee args :: rest) f [65] ≠ some (v, after, 66 :: tail) := by
  intro done
  obtain ⟨more, eq⟩ := execute_appends p fuel _ f [65] done
  cases eq

-- A short write followed by failure loses only the first chunk's suffix.
-- The second chunk is still observable, so the result need not be one prefix.
private def interrupted : Scenario := {writes := [.limit 1, .failure]}

example : writeOutput interrupted [] 0 [[65, 66], [67]] = [65, 67] := by
  rw [writeOutput]
  change writeOutput interrupted [65] 1 [[66], [67]] = [65, 67]
  rw [writeOutput]
  change writeOutput interrupted [65] 2 [[67]] = [65, 67]
  rw [writeOutput]
  change writeOutput interrupted [65, 67] 3 [] = [65, 67]
  rw [writeOutput]

example : ¬([65, 67] <+: [65, 66, 67]) := by decide

-- Moving the chunk boundary preserves successful output but invalidates
-- the hypothesis of Validated.same_schedules. Here the last byte is lost.
example : writeOutput interrupted [] 0 [[65, 66, 67]] = [65] := by
  rw [writeOutput]
  change writeOutput interrupted [65] 1 [[66, 67]] = [65]
  rw [writeOutput]
  change writeOutput interrupted [65] 2 [] = [65]
  rw [writeOutput]

example : ¬ChunkPrefixes [[65, 66], [67]] [67, 65] := by
  intro bad
  exact (by decide : ¬[67, 65].Sublist [65, 66, 67]) bad.sublist

end Windows.Writer.Tests
