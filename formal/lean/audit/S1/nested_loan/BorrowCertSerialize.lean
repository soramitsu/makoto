import BorrowCertLink

/-! Split the canonical Ofuda encoder at the obligations array. The
pieces use the original encoder recursively. The local framing functions
are checked definitionally against the object and array equations. -/
namespace Makoto.S1.Loans.Nested.Borrow.Sequence.Certificates.Link.Encoding
open NativeProof.CoreJson Windows

abbrev Chunk := CoreBytes.Bytes
abbrev Fields := List (String × J)

private def cat (l r : Chunk) : Chunk := (l.1 + r.1, l.2 + (r.2 <<< (8 * l.1)))
private def byte (n : Nat) : Chunk := (1, n)

private def quoted (s : String) : Option Chunk := do
  let chars := s.toList
  guard (chars.all fun c => 32 ≤ c.toNat && c.toNat ≤ 126 && c.toNat != 34 && c.toNat != 92)
  let text := chars.foldr (fun c acc => cat (byte c.toNat) acc) (byte 34)
  return cat (byte 34) text

private def contents (xs : List Chunk) : Chunk :=
  xs.foldr (fun x acc => cat x (if acc.1 == 0 then acc else cat (byte 44) acc)) (0,0)

private def bracket (first last : Nat) (xs : List Chunk) : Chunk :=
  cat (byte first) (cat (contents xs) (byte last))

def member (n : Nat) : String × J → Option Chunk := fun (key,value) => do
  return cat (← quoted key) (cat (byte 58) (← CoreBytes.encode n value))

private theorem encodeObject {n : Nat} {fields : Fields} {out : List Chunk}
    (encoded : fields.mapM (member n) = some out) :
    CoreBytes.encode (n+1) (.obj fields) = some (bracket 123 125 out) := by
  rw [CoreBytes.encode]
  change (do
    let parts ← fields.mapM (member n)
    return bracket 123 125 parts : Option Chunk) = _
  rw [encoded]
  rfl

private theorem encodeArray {n : Nat} {rows : List J} {out : List Chunk}
    (encoded : rows.mapM (CoreBytes.encode n) = some out) :
    CoreBytes.encode (n+1) (.arr rows) = some (bracket 91 93 out) := by
  rw [CoreBytes.encode,encoded]
  rfl

private def key : Chunk := (13,0x22736e6f69746167696c626f22)
private theorem obligations : quoted "obligations" = some key := by decide +kernel

def join (left a b right : List Chunk) : Chunk :=
  bracket 123 125 (left ++ cat key (cat (byte 58) (bracket 91 93 (a ++ b))) :: right)

def tree (before : Fields) (xs ys : List J) (after : Fields) : J :=
  .obj (before ++ ("obligations",.arr (xs ++ ys)) :: after)

theorem assemble {before after : Fields} {xs ys : List J} {left a b right : List Chunk}
    (pre : before.mapM (member 63) = some left)
    (first : xs.mapM (CoreBytes.encode 62) = some a)
    (last : ys.mapM (CoreBytes.encode 62) = some b)
    (post : after.mapM (member 63) = some right) :
    CoreBytes.encode 64 (tree before xs ys after) = some (join left a b right) := by
  have middle : CoreBytes.encode 63 (.arr (xs ++ ys)) = some (bracket 91 93 (a ++ b)) := by
    apply encodeArray
    rw [List.mapM_append,first,last]
    rfl
  have packed : member 63 ("obligations",.arr (xs ++ ys)) =
      some (cat key (cat (byte 58) (bracket 91 93 (a ++ b)))) := by
    simp only [member,obligations,middle]
    rfl
  unfold tree join
  apply encodeObject
  rw [List.mapM_append,pre,List.mapM_cons,packed,post]
  rfl

end Makoto.S1.Loans.Nested.Borrow.Sequence.Certificates.Link.Encoding
