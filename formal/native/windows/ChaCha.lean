import Std
/-!
ChaCha20 block computation for every 16-word input. The specification uses
parallel quarter rounds and the diagonal-to-column rotation from RFC 8439.
The implementation model follows the in-place schedule of the pinned
OpenSSL portable C core, checked separately by provider_cases/src/source.mkt.
-/

namespace Windows.ChaCha

abbrev Word := BitVec 32

structure Four where
  a : Word
  b : Word
  c : Word
  d : Word
  deriving BEq

structure Matrix where
  a : Four
  b : Four
  c : Four
  d : Four
  deriving BEq

def sum (f : Word → Word → Word) (x y : Matrix) : Matrix :=
  let row := fun u v : Four => Four.mk (f u.a v.a) (f u.b v.b) (f u.c v.c) (f u.d v.d)
  ⟨row x.a y.a, row x.b y.b, row x.c y.c, row x.d y.d⟩

namespace Spec

def add (a b : Word) : Word := BitVec.ofNat 32 (a.toNat + b.toNat)

def half (i j : Nat) (q : Four) : Four :=
  let a := add q.a q.b
  let d := (q.d ^^^ a).rotateLeft i
  let c := add q.c d
  ⟨a, (q.b ^^^ c).rotateLeft j, c, d⟩

def quarter (q : Four) : Four := half 8 7 (half 16 12 q)

def transpose (m : Matrix) : Matrix :=
  ⟨⟨m.a.a, m.b.a, m.c.a, m.d.a⟩, ⟨m.a.b, m.b.b, m.c.b, m.d.b⟩,
   ⟨m.a.c, m.b.c, m.c.c, m.d.c⟩, ⟨m.a.d, m.b.d, m.c.d, m.d.d⟩⟩

def columns (m : Matrix) : Matrix :=
  let t := transpose m
  transpose ⟨quarter t.a, quarter t.b, quarter t.c, quarter t.d⟩

def shift (q : Four) : Four := ⟨q.b, q.c, q.d, q.a⟩

def doubleRound (m : Matrix) : Matrix :=
  let t := columns m
  let u := columns ⟨t.a, shift t.b, shift (shift t.c), shift (shift (shift t.d))⟩
  ⟨u.a, shift (shift (shift u.b)), shift (shift u.c), shift u.d⟩

def rounds : Nat → Matrix → Matrix
  | 0, m => m
  | k+1, m => rounds k (doubleRound m)

def block (m : Matrix) := sum add (rounds 10 m) m
end Spec

namespace Provider

def rot (x : Word) (n : Nat) := (x <<< n) ||| (x >>> (32 - n))

def quarter (q : Four) : Four :=
  let a := q.a + q.b
  let d := rot (q.d ^^^ a) 16
  let c := q.c + d
  let b := rot (q.b ^^^ c) 12
  let a := a + b
  let d := rot (d ^^^ a) 8
  let c := c + d
  let b := rot (b ^^^ c) 7
  ⟨a, b, c, d⟩

def schedule (f : Four → Four) (m : Matrix) : Matrix :=
  let ⟨v0,v1,v2,v3⟩ := m.a
  let ⟨v4,v5,v6,v7⟩ := m.b
  let ⟨v8,v9,v10,v11⟩ := m.c
  let ⟨v12,v13,v14,v15⟩ := m.d
  let ⟨v0,v4,v8,v12⟩ := f ⟨v0,v4,v8,v12⟩
  let ⟨v1,v5,v9,v13⟩ := f ⟨v1,v5,v9,v13⟩
  let ⟨v2,v6,v10,v14⟩ := f ⟨v2,v6,v10,v14⟩
  let ⟨v3,v7,v11,v15⟩ := f ⟨v3,v7,v11,v15⟩
  let ⟨v0,v5,v10,v15⟩ := f ⟨v0,v5,v10,v15⟩
  let ⟨v1,v6,v11,v12⟩ := f ⟨v1,v6,v11,v12⟩
  let ⟨v2,v7,v8,v13⟩ := f ⟨v2,v7,v8,v13⟩
  let ⟨v3,v4,v9,v14⟩ := f ⟨v3,v4,v9,v14⟩
  ⟨⟨v0,v1,v2,v3⟩, ⟨v4,v5,v6,v7⟩, ⟨v8,v9,v10,v11⟩, ⟨v12,v13,v14,v15⟩⟩

def loop : Nat → Matrix → Matrix
  | 0, m => m
  | 1, m => schedule quarter m
  | n+2, m => loop n (schedule quarter m)

def block (m : Matrix) := sum (· + ·) (loop 20 m) m
end Provider

theorem add_correct (a b : Word) : a + b = Spec.add a b := by
  simp [Spec.add, BitVec.ofNat_add]

theorem quarter_correct (q : Four) : Provider.quarter q = Spec.quarter q := by
  simp only [Spec.quarter, Spec.half, Provider.quarter, add_correct,
    BitVec.rotateLeft_def, Provider.rot]

theorem schedule_correct (m : Matrix) :
    Provider.schedule Provider.quarter m = Spec.doubleRound m := by
  rw [funext quarter_correct]
  rfl

theorem rounds_correct (n : Nat) (m : Matrix) :
    Provider.loop (2 * n) m = Spec.rounds n m := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ, Provider.loop, schedule_correct, ih, Spec.rounds]

theorem block_correct (m : Matrix) : Provider.block m = Spec.block m := by
  unfold Provider.block Spec.block
  rw [show 20 = 2 * 10 from rfl, rounds_correct, funext (fun a => funext (add_correct a))]

-- On little-endian hosts each output word supplies these four byte values.
theorem byte_correct (w : Word) (i : Fin 4) :
    ((w >>> (8*i.val)).setWidth 8).toNat = (w.toNat / 256^i.val) % 256 := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_mul]

-- Length guards for the host ChaCha20-Poly1305 adapter. Model both the
-- signed int restriction on updates and the 16-byte trailing tag.
def admitted (encrypt : Bool) (key nonce aadCap aad dataCap used cap : Nat) : Prop :=
  ¬ (key ≠ 32 ∨ nonce ≠ 12 ∨ aad > aadCap ∨ aad > 2^31 - 1 ∨ used > dataCap ∨
     used > 2^31 - 1 - 16 ∨ (encrypt = false ∧ used < 16)) ∧
    (if encrypt then used + 16 else used - 16) ≤ cap

theorem windows (encrypt : Bool) (key nonce aadCap aad dataCap used cap : Nat)
    (ok : admitted encrypt key nonce aadCap aad dataCap used cap) :
    let body := if encrypt then used else used - 16
    key = 32 ∧ nonce = 12 ∧ aad ≤ aadCap ∧ aad < 2^31 ∧ body + 16 < 2^31 ∧
    body ≤ dataCap ∧ body ≤ cap ∧
    (if encrypt then body + 16 ≤ cap else body + 16 = used ∧ used ≤ dataCap) := by
  cases encrypt <;> simp [admitted] at * <;> omega

end Windows.ChaCha
