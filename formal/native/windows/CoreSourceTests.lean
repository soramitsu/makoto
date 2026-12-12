import CoreSource

namespace Windows.Source.Tests

private def single (body : List Stmt) : Program := ⟨[some ⟨1, body⟩], 0⟩

private def binary (op : Op) (a b : Nat) : Program :=
  single [.bind 0 (.binary op (.lit a) (.lit b)), .ret (.copy 0)]

-- Checked arithmetic and casts cannot give a wrapping answer.
example : evaluate (binary .add8 255 1) [] = none := by rfl
example : evaluate (binary .sub 0 1) [] = none := by rfl
example : evaluate (binary .addWrap8 255 1) [] = some (0, ⟨[], [], 0⟩) := by rfl
example : evaluate (binary .subWrap8 0 1) [] = some (255, ⟨[], [], 0⟩) := by rfl
example : evaluate (single [.bind 0 (.cast8 (.lit 256)), .ret (.copy 0)]) [] = none := by rfl

-- A nested reborrow must preserve changes to the caller's buffer.
private def reborrow (index : Nat) : Program :=
  ⟨[some ⟨1, [.call 0 1 [.scratch 2], .ret (.copy 0)]⟩,
    some ⟨3, [.call 1 2 [.mut 0], .check 1 0 (.lit 1), .bind 2 (.load 0 1), .ret (.copy 2)]⟩,
    some ⟨2, [.check 1 0 (.lit index), .store 0 1 (.lit 99), .ret (.lit 0)]⟩], 0⟩

example : evaluate (reborrow 1) [] = some (99, ⟨[], [], 0⟩) := by cbv
example : evaluate (reborrow 0) [] = some (0, ⟨[], [], 0⟩) := by cbv
example : evaluate (reborrow 2) [] = none := by cbv
example : evaluate (reborrow 1) [] 2 = none := by cbv
example : evaluate (single [.ret (.copy 0)]) [] = none := by rfl
example : evaluate (single [.call 0 1 [], .ret (.copy 0)]) [] = none := by rfl

end Windows.Source.Tests
