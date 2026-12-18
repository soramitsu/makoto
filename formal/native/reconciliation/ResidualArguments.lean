import ResidualStoresMemory

/-!
Decode the eight two-word slice descriptors from the incoming register
file and byte memory. The last pointer is passed on the stack. Only the
caller-visible bytes are modeled here. The private stack is a separate
region in the addressed interpreter.
-/
namespace NiuePay.A64.Residual.Arguments
open NiuePay.Batch Bytes
set_option autoImplicit false
set_option maxHeartbeats 4000000

abbrev Registers := Nat → Word
abbrev Slice := Word × Word

structure Inputs where
  k : Slice
  s : Slice
  c : Slice
  w : Slice
  n : Slice
  ac : Slice
  af : Slice
  f : Slice

def Inputs.slot (a : Inputs) : Nat → Slice
  | 0 => a.k
  | 1 => a.s
  | 2 => a.c
  | 3 => a.w
  | 4 => a.n
  | 5 => a.ac
  | 6 => a.af
  | _ => a.f

def Inputs.lengths (a : Inputs) : Lengths :=
  ⟨a.k.2, a.s.2, a.c.2, a.w.2, a.n.2, a.ac.2, a.af.2, a.f.2⟩

def Inputs.bases (a : Inputs) : Bases := fun j => (a.slot j).1

def pointer (x : Registers) (last : Word) (c : Nat) := if c = 7 then last else x (c+1)

def descriptor (m : Memory) (p : Word) : Option Slice := do
  return (← Stores.readWord m p 0, ← Stores.readWord m p 1)

def decode (m : Memory) (x : Registers) (sp : Word) : Option Inputs := do
  let last ← Stores.readWord m sp 0
  let rd := fun c => descriptor m (pointer x last c)
  return ⟨← rd 0, ← rd 1, ← rd 2, ← rd 3, ← rd 4, ← rd 5, ← rd 6, ← rd 7⟩

def AtWord (m : Memory) (p : Word) (j : Nat) (v : Word) :=
  ∀ k, k < 8 → m (Stores.address p j k) = some (lane v k)

def Private (sp : Word) (start size : Nat) :=
  start + size ≤ sp.toNat - 544 ∨ sp.toNat ≤ start

structure Convention (m : Memory) (x : Registers) (sp last : Word) (a : Inputs) : Prop where
  aligned : sp.toNat % 16 = 0
  low : 544 ≤ sp.toNat
  high : sp.toNat + 8 ≤ 2^64
  stack : AtWord m sp 0 last
  span : ∀ c, c < 8 → let p := pointer x last c
    p.toNat % 8 = 0 ∧ p.toNat + 16 ≤ 2^64 ∧ Private sp p.toNat 16 ∧ Stores.Separate (x 0) p.toNat 16
  base : ∀ c, c < 8 → AtWord m (pointer x last c) 0 (a.slot c).1
  length : ∀ c, c < 8 → AtWord m (pointer x last c) 1 (a.slot c).2
  columns : a.lengths.valid → ∀ c, c < 8 →
    Private sp (a.bases c).toNat (a.lengths.kind.toNat * stride c)

variable {m after : Memory} {x : Registers} {sp last : Word} {a : Inputs}

theorem arguments (h : Convention m x sp last a) : decode m x sp = some a := by
  have stack : Stores.readWord m sp 0 = some last := littleEndian _ _ h.stack
  have rd (c : Nat) (hc : c < 8) : descriptor m (pointer x last c) = some (a.slot c) := by
    unfold descriptor Stores.readWord
    rw [littleEndian _ _ (h.base c hc), littleEndian _ _ (h.length c hc)]
    rfl
  unfold decode
  rw [stack]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [rd 0 (by decide), rd 1 (by decide), rd 2 (by decide), rd 3 (by decide),
      rd 4 (by decide), rd 5 (by decide), rd 6 (by decide), rd 7 (by decide)]
  rfl

private theorem preserve {base p v : Word} {j : Nat} (fr : Stores.Framed base m after)
    (fit : p.toNat + 16 ≤ 2^64) (sep : Stores.Separate base p.toNat 16)
    (hj : j < 2) (old : AtWord m p j v) : AtWord after p j v := by
  intro k hk
  rw [fr, old k hk]
  unfold Stores.outside Stores.address Stores.slotAddress
  have addr : (p + BitVec.ofNat 64 (8*j) + BitVec.ofNat 64 k).toNat =
      p.toNat + 8*j + k := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show 8*j < 2^64 by omega),
        Nat.mod_eq_of_lt (show p.toNat + 8*j < 2^64 by omega),
        Nat.mod_eq_of_lt (show k < 2^64 by omega), Nat.mod_eq_of_lt (by omega)]
  rw [addr]
  unfold Stores.Separate at sep
  omega

theorem stable (h : Convention m x sp last a) (fr : Stores.Framed (x 0) m after)
    (stack : ∀ p : Word, sp.toNat - 544 ≤ p.toNat → p.toNat < sp.toNat + 8 → after p = m p) :
    Convention after x sp last a := by
  refine { h with stack := ?_, base := ?_, length := ?_ }
  · intro k hk
    rw [stack, h.stack k hk]
    all_goals
      have bound := h.high
      have addr : (Stores.address sp 0 k).toNat = sp.toNat + k := by
        rw [Stores.address, Stores.slotAddress, BitVec.toNat_add, BitVec.toNat_add,
          BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mul_zero, Nat.zero_mod, Nat.add_zero,
          Nat.mod_eq_of_lt sp.isLt, Nat.mod_eq_of_lt (show k < 2^64 by omega),
          Nat.mod_eq_of_lt (by omega)]
      rw [addr]
      omega
  · intro c hc
    exact preserve fr (h.span c hc).2.1 (h.span c hc).2.2.2 (by decide) (h.base c hc)
  · intro c hc
    exact preserve fr (h.span c hc).2.1 (h.span c hc).2.2.2 (by decide) (h.length c hc)

#print axioms arguments
#print axioms stable
end NiuePay.A64.Residual.Arguments
