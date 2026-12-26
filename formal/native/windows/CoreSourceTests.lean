import SourceRefinement

namespace Windows.Source.Tests

-- No choice of serialization depth or witness tree can turn these exact
-- bytes ({"entry":0,"fns":[]}) into an executable entry.
example (pe : Option Image) (feed : List (Fin 256) → Scenario) (reads : Nat) :
    ¬Validated (20,0x7d5d5b3a22736e66222c303a227972746e65227b) pe feed reads := by
  intro valid
  obtain ⟨_, _, _, encoded, decoded⟩ := valid.admitted
  have canonical : CoreBytes.encode 3 (.obj [("entry", .nat 0), ("fns", .arr [])]) =
      some (20,0x7d5d5b3a22736e66222c303a227972746e65227b) := by decide +kernel
  cases CoreBytes.encode_injective canonical encoded
  contradiction

private def single (body : List Stmt) : Program := ⟨[some ⟨1, body⟩], 0⟩

private def binary (op : Op) (a b : Nat) : Program :=
  single [.bind 0 (.binary op (.lit a) (.lit b)), .ret (.copy 0)]

-- Checked arithmetic and casts cannot give a wrapping answer.
example : evaluate (binary .add8 255 1) [] = none := by rfl
example : evaluate (binary .sub 0 1) [] = none := by rfl
example : evaluate (binary .addWrap8 255 1) [] = some (0, ⟨[], [], 0⟩) := by rfl
example : evaluate (binary .subWrap8 0 1) [] = some (255, ⟨[], [], 0⟩) := by rfl
example : evaluate (binary .and8 240 170) [] = some (160, ⟨[], [], 0⟩) := by rfl
example : evaluate (binary .or8 240 170) [] = some (250, ⟨[], [], 0⟩) := by rfl
example : evaluate (binary .xor8 240 170) [] = some (90, ⟨[], [], 0⟩) := by rfl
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

-- A nested scratch call cannot return a different byte at any other depth.
example : ¬Returns (reborrow 1) [] 0 ⟨[], [], 0⟩ := by
  have ok : Returns (reborrow 1) [] 99 ⟨[], [], 0⟩ := ⟨128, by cbv⟩
  intro bad
  exact (by decide : 99 ≠ 0) (ok.unique bad).1

-- The second read is EOF for singleton inputs. Larger inputs must keep
-- the entire suffix. The execution argument uses no bound on that suffix.
private def twice := single [.read 0, .read 0, .ret (.lit 7)]

example (input : List (Fin 256)) (fuel : Nat) (le : 3 ≤ fuel) :
    evaluate twice input fuel = some (7, ⟨input.drop 2, [], 2⟩) := by
  have done : evaluate twice input 3 = some (7, ⟨input.tail.tail, [], 2⟩) := by rfl
  have run : Returns twice input 7 ⟨input.tail.tail, [], 2⟩ := ⟨3, done⟩
  have remaining : input.tail.tail = input.drop 2 := run.remaining
  rw [← remaining]
  exact evaluate_extends twice input le done

-- A byte read in a callee may select the return value. Once that byte
-- is available, the callee and its caller cannot inspect the replacement.
private def firstByte : Program :=
  ⟨[some ⟨1, [.call 0 1 [], .ret (.copy 0)]⟩,
    some ⟨2, [.read 0, .switch (.copy 0) 1 [.ret (.copy 1)] [.ret (.lit 254)]]⟩], 0⟩

example (tail : List (Fin 256)) : Returns firstByte (17 :: tail) 17 ⟨tail, [], 1⟩ := by
  have before : Returns firstByte [17, 91] 17 ⟨[91], [], 1⟩ := ⟨8, by rfl⟩
  exact before.replace_unread (by decide) tail

-- Replacing an observed EOF by a byte can change the result.
example : evaluate firstByte [] 8 = some (254, ⟨[], [], 1⟩) := by rfl
example : ¬Returns firstByte [17] 254 ⟨[], [], 1⟩ := by
  have ran : Returns firstByte [17] 17 ⟨[], [], 1⟩ := ⟨8, by rfl⟩
  intro bad
  exact (by decide : 17 ≠ 254) (ran.unique bad).1

end Windows.Source.Tests
