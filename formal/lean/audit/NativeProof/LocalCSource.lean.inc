import LocalCHex

/-!
Input to the direct C proof. Capture entire files, without filtering by
function name, looking up a Clang node or importing an execution trace.
The reader accepts only ASCII and a final LF. Line numbers are one-based.
The kernel checks the slices and equalities against these literals.
-/
namespace NativeProof.LocalCSource

abbrev File := List String

open Lean Elab Term in
elab "cSource% " path:str : term => do
  let raw ← IO.FS.readBinFile path.getString
  unless raw.data.all (fun b => b == 10 || b == 9 || (32 ≤ b && b ≤ 126)) do
    throwError "unexpected C source character"
  let some s := String.fromUTF8? raw | throwError "invalid source"
  let parts := s.splitOn "\n"
  unless parts.getLast? == some "" do throwError "missing final newline"
  let lines := parts.dropLast
  unless (String.intercalate "\n" lines ++ "\n").toUTF8 == raw do
    throwError "incomplete C input"
  let mut chunks := []
  let mut rest := lines
  for _ in [:(lines.length + 63) / 64] do
    let part ← Meta.mkListLit (mkConst ``String) ((rest.take 64).map mkStrLit)
    chunks := part :: chunks
    rest := rest.drop 64
  unless rest.isEmpty do throwError "truncated C file"
  let ty := mkApp (mkConst ``List [Level.zero]) (mkConst ``String)
  let blocks ← Meta.mkListLit ty chunks.reverse
  Meta.mkAppM ``List.flatten #[blocks]

def atLine (file : File) (first : Nat) (lines : File) : Prop :=
  (file.drop (first-1)).take lines.length = lines

end NativeProof.LocalCSource
