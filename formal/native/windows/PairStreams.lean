import Entries

namespace Windows

-- Both reads occur even when the first one reaches EOF.
def pairStream (xs : List (Fin 256)) : Scenario :=
  { input := xs.map (fun b => .byte b.val) ++ [.eof, .eof] }

def pairExpected (xs : List (Fin 256)) : Observation :=
  match xs with
  | [] => ⟨[], 16, [], []⟩
  | [x] => ⟨[], (x.val + 256 - 7) % 256, [], []⟩
  | x :: y :: _ => ⟨[], (x.val + 256 - y.val) % 256, [], []⟩

theorem pair_all_streams {file : Option Image}
    (eof : Checks file { input := [.eof, .eof] } ⟨[], 16, [], []⟩)
    (single : ∀ x : Nat, x < 256 →
      Checks file { input := [.byte x, .eof] } ⟨[], (x + 256 - 7) % 256, [], []⟩)
    (both : ∀ x y : Nat, x < 256 → y < 256 →
      Checks file { input := [.byte x, .byte y] } ⟨[], (x + 256 - y) % 256, [], []⟩) :
    ∀ input, Checks file (pairStream input) (pairExpected input) := by
  intro input
  match input with
  | [] => exact eof
  | [x] => exact (single x.val x.isLt).append [.eof]
  | x :: y :: tail => exact (both x.val y.val x.isLt y.isLt).append (pairStream tail).input

end Windows
