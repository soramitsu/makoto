import Packed
import DiagnosticProof

namespace Windows

-- The two saved input words occupy 16 bytes. On x86-64 one byte of
-- an old return address also depends on the second read. All other
-- stack bytes and the complete pointer-tag maps must agree.
def patchBytes (cut value bytes : Nat) : Nat :=
  let old := if cut = 3912 then putBits bytes (8*3880) 8 (value >>> 128) else bytes
  putBits old (8*cut) (8*16) value

def patch (cut value : Nat) (s : State) : State :=
  {s with stack := {s.stack with bytes := patchBytes cut value s.stack.bytes}}

def patchResult (cut value : Nat) : Result → Result
  | .inl o => .inl o
  | .inr t => .inr (patch cut value t)

def below (cut : Nat) (addr : Val) (n : Nat) : Bool :=
  match addr with
  | .stack a => decide (a+n ≤ cut ∧ (cut = 3912 → a+n ≤ 3880 ∨ 3881 ≤ a))
  | _ => true

theorem patch_load (p : Image) (s : State) (cut value : Nat) (addr : Val)
    (n : Nat) (ok : below cut addr n = true) :
    load p (patch cut value s) addr n = load p s addr n := by
  cases addr
  case stack a =>
    have disjoint := of_decide_eq_true ok
    have read : readBits (patchBytes cut value s.stack.bytes) (8*a) (8*n)
        = readBits s.stack.bytes (8*a) (8*n) := by
      unfold patchBytes
      rw [readBits_putBits_disjoint _ _ _ _ _ _ (by omega)]
      split
      · exact readBits_putBits_disjoint _ _ _ _ _ _ (by omega)
      · rfl
    have same : (patch cut value s).stack.load a n = s.stack.load a n := by
      simp only [patch, Storage.load, read]
      rfl
    simp only [load, same]
    rfl
  all_goals rfl

private theorem put_test (n lo width v i : Nat) :
    (putBits n lo width v).testBit i = if lo ≤ i ∧ i - lo < width then v.testBit (i-lo) else n.testBit i := by
  simp only [putBits, readBits, Nat.testBit_xor, Nat.testBit_shiftLeft,
    Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : lo ≤ i
  · by_cases h' : i - lo < width
    · have e : lo + (i - lo) = i := by omega
      simp [h, h', e]
    · simp [h, h']
  · simp [h]


private theorem swap_bits (r i a j b v w : Nat) (h : i+a ≤ j ∨ j+b ≤ i) :
    putBits (putBits r i a v) j b w = putBits (putBits r j b w) i a v := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [put_test]
  split <;> split <;> first | rfl | omega

theorem patch_store (p : Image) (s : State) (cut value : Nat) (addr : Val)
    (n : Nat) (v : Val) (ok : below cut addr n = true) :
    store p (patch cut value s) addr n v = (store p s addr n v).map (patch cut value) := by
  cases addr <;> try rfl
  all_goals
    simp only [store, Option.bind_eq_bind, Option.pure_def, Option.map_bind, Function.comp_def,
      Option.map_some]
    try rfl
  case stack a =>
    have disjoint := of_decide_eq_true ok
    simp only [patch, Storage.put, patchBytes]
    rw [swap_bits _ (8*cut) _ _ _ _ _ (by omega)]
    split
    · rw [swap_bits _ (8*3880) _ _ _ _ _ (by omega)]
    · rfl
  split
  · simp only [Option.map_bind, Function.comp_def]
    apply Option.bind_congr
    intro _ _
    apply Option.bind_congr
    intro selector _
    cases selector <;> simp only [Option.map_bind, Function.comp_def,
      Option.map_some, Option.map_none] <;> rfl
  · rfl

end Windows
