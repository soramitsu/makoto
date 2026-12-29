import DataErasedVarint

/-! Local meanings at the eleven specification slots reached by the field.
    The reader accepts at most ten base-128 digits. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Varint
open Schema Little
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 8192

def width (x : Int) : Int :=
  if x < 128 then 1 else if x < 16384 then 2 else if x < 2097152 then 3
  else if x < 268435456 then 4 else if x < 34359738368 then 5
  else if x < 4398046511104 then 6 else if x < 562949953421312 then 7
  else if x < 72057594037927936 then 8 else if x < 9223372036854775808 then 9 else 10

theorem bound (x : Int) : 1 ≤ width x ∧ width x ≤ 10 := by
  unfold width
  repeat' first | omega | split

theorem keyBound {n : Int} (valid : n ≤ 536870911) : width (n*8) ≤ 5 := by
  unfold width
  repeat' first | omega | split

def horner (s a b t : Image) : Image :=
  if b.num ≤ a.num ∨ a.num < 0 ∨ s.children.length < b.num then t
  else .int (eval s.children a.num b.num t.num)

theorem hornerNum (s a b t : Image) :
    (horner s a b t).num = eval s.children a.num b.num t.num := by
  unfold horner
  split
  · rename_i bad
    rw [eval]
    split
    · rfl
    · rw [if_pos (by omega)]
  · rfl

theorem hornerInt (s a b : Image) (t : Int) :
    horner s a b (.int t) = .int (eval s.children a.num b.num t) := by
  unfold horner
  split
  · rename_i bad
    rw [eval]
    split
    · rfl
    · rw [if_pos (by omega)]
  · rfl

noncomputable def interpret : Nat → List Image → Image
  | 0,[s,a] => atByte s.children a.num
  | 1,[b] => low b
  | 2,[s,a,b,t] => horner s a b t
  | 4,[s,a,e,l] => stop s.children a e.num l.num
  | 5,[s,a,e,c] => judged (Ok s.children a e.num c)
  | 7,[s,a,b] => judged (Shape s.children a.num b.num)
  | 8,[s,a,b] => judged (Minimal s.children a.num b.num)
  | 9,[x] => .int (width x.num)
  | 10,[n,w] => .int (n.num*8 + w.num)
  | 11,[n] => .int (width (n.num*8))
  | 12,[s,r,a,b] => judged (Wrote s.children r.children a.num b.num)
  | _,_ => .unit

noncomputable abbrev wire : Meaning where
  value := interpret
  truth i args := (interpret i args).yes

attribute [local instance] wire
abbrev Rule := { q : Interleaved.Table.Shapes.Pattern // q.Valid }

def unary (i : Nat) (a : Term) : Term := .app i (.cons a .nil)
def binary (i : Nat) (a b : Term) : Term := .app i (.cons a (.cons b .nil))
def ternary (i : Nat) (a b c : Term) : Term := .app i (.cons a (.cons b (.cons c .nil)))
abbrev read0 (s a b : Term) := call 2 s a b (.int 0)
abbrev stopAt10 (s a e : Term) := call 4 s a e (plus a 10)
abbrev ok (s a e : Term) := call 5 s a e (.node .Bool (.bool true) .nil)
abbrev shape := ternary 7
abbrev minimal := ternary 8
abbrev size := unary 9
abbrev key (n : Term) := binary 10 n (.int 0)
abbrev keySize := unary 11
abbrev last (a : Term) := Term.bin .sub a (.int 1)

variable {p : Program} {ρ : Valuation} {s a b r t : Term}

theorem valRead : (read0 s a b).val p ρ =
    .int (eval (s.val p ρ).children (a.val p ρ).num (b.val p ρ).num 0) := hornerInt _ _ _ _

theorem valStop : (stopAt10 s a b).val p ρ =
    stop (s.val p ρ).children (a.val p ρ) (b.val p ρ).num ((a.val p ρ).num+10) := rfl

theorem holdsOk : (ok s a b).holds p ρ ↔
    Ok (s.val p ρ).children (a.val p ρ) (b.val p ρ).num (.bool true) := judgedYes

theorem holdsShape : (shape s a b).holds p ρ ↔
    Shape (s.val p ρ).children (a.val p ρ).num (b.val p ρ).num := judgedYes

theorem holdsMinimal : (minimal s a b).holds p ρ ↔
    Minimal (s.val p ρ).children (a.val p ρ).num (b.val p ρ).num := judgedYes

theorem holdsWrote : (wrote s r a b).holds p ρ ↔
    Wrote (s.val p ρ).children (r.val p ρ).children (a.val p ρ).num (b.val p ρ).num := judgedYes

theorem valSize : (size t).val p ρ = .int (width (t.val p ρ).num) := rfl
theorem valKey : (key t).val p ρ = .int ((t.val p ρ).num * 8) := by
  change Image.int ((t.val p ρ).num * 8 + 0) = _
  rw [Int.add_zero]
theorem valKeySize : (keySize t).val p ρ = .int (width ((t.val p ρ).num * 8)) := rfl
theorem atIndex : (Little.get s a).val p ρ = cell (s.val p ρ).children (a.val p ρ).num := rfl

#print axioms hornerInt
#print axioms valSize
#print axioms holdsShape
end Makoto.S1.Raw.Full.Goal.Erased.Varint
