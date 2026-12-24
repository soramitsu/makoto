import Std

/-! CPY, CPYF, SET and SETG from instruction inputs to the principal loop.
    The default direction choice is false. Both boundary stages choose
    zero bytes in the pinned implementation. -/
namespace NiuePay.IntegratedMemory
set_option autoImplicit false
set_option maxHeartbeats 8000000

inductive Kind where
  | cpy | cpyf | set | setg
  deriving DecidableEq, Repr

inductive Mode where
  | signedForward | signedReverse | unsignedForward | unsignedReverse
  deriving DecidableEq, Repr

structure Input where
  kind : Kind
  optionA : Bool
  dst : BitVec 64
  src : BitVec 64
  size : BitVec 64

structure Args where
  mode : Mode
  dst : BitVec 64
  src : BitVec 64
  total : BitVec 64
  deriving DecidableEq, Repr

def copy (k : Kind) : Bool := k == .cpy || k == .cpyf

/-- Saturation follows the decoded operation, including the granule case. -/
def limit (i : Input) : BitVec 64 :=
  match i.kind with
  | .cpy => if i.size.toNat ≥ 2^55 then 0x007fffffffffffff else i.size
  | .setg => if i.size.toNat ≥ 2^63 then 0x7ffffffffffffff0 else i.size
  | _ => if i.size.toNat ≥ 2^63 then 0x7fffffffffffffff else i.size

def forward (i : Input) : Bool :=
  if i.kind ≠ .cpy then true else
    let s := i.src.setWidth 56
    let d := i.dst.setWidth 56
    let n := (limit i).setWidth 56
    if s > d ∧ s < d+n then true else
    if s < d ∧ s+n > d then false else false

def prepare (i : Input) : Args :=
  let n := limit i
  let d := i.dst + n
  let s := if copy i.kind then i.src + n else i.src
  if i.optionA then
    if forward i then ⟨.signedForward,d,s,-n⟩ else ⟨.signedReverse,i.dst,i.src,n⟩
  else
    if forward i then ⟨.unsignedForward,i.dst,i.src,n⟩ else ⟨.unsignedReverse,d,s,n⟩

def Valid (i : Input) : Prop :=
  i.kind = .setg → (limit i).toNat % 16 = 0 ∧ ((limit i) ≠ 0 → i.dst.toNat % 16 = 0)

theorem bounded (i : Input) : (limit i).toNat < 2^63 := by
  unfold limit
  split <;> split <;> first | decide | omega

theorem nonnegative (i : Input) : (limit i).toInt = ↑(limit i).toNat := by
  rw [BitVec.toInt_eq_toNat_cond,if_pos (by have := bounded i; omega)]

theorem negated (i : Input) : (-(limit i)).toInt = -↑(limit i).toNat := by
  have h := bounded i
  have val : BitVec.ofInt 64 (-↑(limit i).toNat) = -(limit i) := by
    rw [BitVec.ofInt_neg,BitVec.ofInt_natCast,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  exact val ▸ BitVec.toInt_ofInt_eq_self (w := 64) (by decide)
    (n := -↑(limit i).toNat) (by omega) (by omega)

theorem signedForward (i : Input) (h : (prepare i).mode = .signedForward) :
    (prepare i).total.toInt = -↑(limit i).toNat := by
  simp only [prepare] at *
  split <;> split <;> simp_all [negated]

theorem signedReverse (i : Input) (h : (prepare i).mode = .signedReverse) :
    (prepare i).total.toInt = ↑(limit i).toNat := by
  simp only [prepare] at *
  split <;> split <;> simp_all [nonnegative]

theorem unsigned (i : Input)
    (h : (prepare i).mode = .unsignedForward ∨ (prepare i).mode = .unsignedReverse) :
    (prepare i).total = limit i := by
  simp only [prepare] at *
  split <;> split <;> simp_all

theorem direction (i : Input)
    (h : (prepare i).mode = .signedReverse ∨ (prepare i).mode = .unsignedReverse) :
    i.kind = .cpy := by
  by_cases bad : i.kind = .cpy
  · exact bad
  simp [prepare,forward,bad] at h
  split at h <;> simp_all

theorem aligned (i : Input) (valid : Valid i) (g : i.kind = .setg) :
    (limit i).toNat % 16 = 0 ∧ ((limit i) ≠ 0 → (prepare i).dst.toNat % 16 = 0) := by
  obtain ⟨a,b⟩ := valid g
  refine ⟨a,fun nonzero => ?_⟩
  have d := b nonzero
  simp only [prepare]
  split <;> split <;> simp only [BitVec.toNat_add] <;> omega

#print axioms bounded
#print axioms nonnegative
#print axioms negated
#print axioms signedForward
#print axioms signedReverse
#print axioms unsigned
#print axioms direction
#print axioms aligned
end NiuePay.IntegratedMemory
