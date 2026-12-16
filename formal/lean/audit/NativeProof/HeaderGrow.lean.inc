import GrowC
import AppendC

/-!
One mk_fn28 reservation. A successful allocation writes the capacity
inside mk_vec_grow, after any old-buffer copy and release. The caller
assigns the returned pointer on *every* path. It writes the length
only after storing the new entry. Here a pointer is only a number.
The arena proof supplies the validity of each nonempty buffer and the
fresh address on a grant. An empty buffer can carry a sentinel.
-/
namespace NativeProof.HeaderGrow
open WideReserve (slots)
open ByteReserve (Word)
open GrowC (Receipt)

def next (cap : Nat) : Nat := if cap = 0 then 1 else cap * 2

-- Above the doubling threshold the helper asks for the exact length.
def target (cap : Nat) : Nat :=
  if cap ≤ slots 48 / 2 then next cap else cap + 1

def reserve (len cap ptr : Nat) (fresh : Option Nat) : Receipt :=
  GrowC.requested len cap 1 (some ptr) fresh

-- Pairs give the byte offset in the inline header and the assigned word.
-- Recognize the inner store by its successful allocation event. On failure
-- the unchanged capacity is never assigned, even if the pointer is.
def stores (len : Nat) (r : Receipt) : List (Nat × Nat) :=
  let inner := match r.events with
    | .alloc _ (some _) :: _ => [(16, r.cap)]
    | _ => []
  let outer := [(0, r.ptr.getD 0)]
  let n := BitVec.ofNat 64 len
  let c := BitVec.ofNat 64 r.cap
  inner ++ outer ++
    (if r.ok = true ∧ n < c then [(8, (n + 1).toNat)] else [])

def writes (len cap ptr : Nat) (fresh : Option Nat) : List (Nat × Nat) :=
  stores len (reserve len cap ptr fresh)

variable {len cap : Nat}

private theorem target_eq (cap : Nat) :
    (if cap ≤ slots 48 / 2 ∧ cap * 2 > cap + 1 then cap * 2 else cap + 1) =
      target cap := by
  unfold target next
  by_cases half : cap ≤ slots 48 / 2
  · rw [if_pos half]
    split <;> split <;> omega
  · rw [if_neg half, if_neg (by omega)]

theorem receipt (ptr : Nat) (fresh : Option Nat) (room : len ≤ cap) (budget : cap ≤ slots 48) :
    reserve len cap ptr fresh =
      if len < cap then ⟨true, cap, some ptr, []⟩
      else if cap = slots 48 then ⟨false, cap, some ptr, []⟩
      else GrowC.purchase cap (target cap) 48 (some ptr) fresh := by
  have bound : slots 48 < 2^64 - 1 := by decide
  have leq : (BitVec.ofNat 64 len).toNat = len := Nat.mod_eq_of_lt (by omega)
  have ceq : (BitVec.ofNat 64 cap).toNat = cap := Nat.mod_eq_of_lt (by omega)
  have valid : BitVec.ofNat 64 len ≤ BitVec.ofNat 64 cap := by
    simpa only [BitVec.le_def, leq, ceq] using room
  rw [reserve, GrowC.requested, GrowC.receipt _ _ _ _ _ _ valid (by decide),
    WideReserve.agree _ _ _ _ valid (by decide), leq, ceq]
  have fit : len + 1 < 2^64 := by omega
  rw [show (BitVec.ofNat 64 1).toNat = 1 by decide, show (48 : Word).toNat = 48 by decide]
  simp only [WideReserve.interpPlan, ByteReserve.checkedAdd, if_pos fit]
  by_cases ready : len < cap
  · simp [ready, show len + 1 ≤ cap by omega]
  have same : len = cap := by omega
  subst len
  by_cases full : cap = slots 48
  · simp [full, show ¬slots 48 + 1 ≤ slots 48 by omega]
  · simp [full, show ¬cap + 1 ≤ cap by omega, show cap + 1 ≤ slots 48 by omega, target_eq]

-- The receipt used for header stores also drives the projected append
-- including the return tag, dropped entry and exact allocation requests.
theorem append (xs : SearchRead.Chain) (e : AppendCore.Entry) (ptr : Nat) (fresh : Option Nat)
    (room : xs.length ≤ cap) (budget : cap ≤ slots 48) :
    let r := reserve xs.length cap ptr fresh
    AppendC.finish AppendC.program xs e r.space =
      .returned (⟨if r.ok then xs ++ [e] else xs, r.cap, r.space.calls, r.ok⟩,
        if r.ok then [] else [e]) := by
  change AppendC.finish AppendC.program xs e (reserve xs.length cap ptr fresh).space =
    .returned (let p := (reserve xs.length cap ptr fresh).space
      (⟨if p.ok then xs ++ [e] else xs, p.cap, p.calls, p.ok⟩, if p.ok then [] else [e]))
  rw [reserve, GrowC.projection _ _ _ _ _ room budget, AppendCore.reserve_one _ _ _ room budget]
  have result := AppendC.owned GrowC.grow GrowC.agrees xs cap e fresh.isNone room budget
  change AppendC.finish AppendC.program xs e (GrowC.grow xs.length cap 1 fresh.isNone) = _ at result
  rw [GrowC.agrees _ _ _ _ room budget (by decide), AppendCore.reserve_one _ _ _ room budget] at result
  exact result

theorem guard (ptr : Nat) (fresh : Option Nat) (room : len ≤ cap) (budget : cap ≤ slots 48)
    (ok : (reserve len cap ptr fresh).ok = true) :
    let after := (reserve len cap ptr fresh).cap
    let n := BitVec.ofNat 64 len
    n < BitVec.ofNat 64 after ∧ (n + 1).toNat = len + 1 ∧
      (n * 48).toNat + 48 = (len + 1) * 48 ∧
      (len + 1) * 48 ≤ after * 48 ∧ after * 48 ≤ ByteReserve.limit := by
  have valid := HistoryTable.space_sound len cap true fresh.isNone room budget
  rw [← AppendCore.reserve_one _ _ _ room budget,
    ← GrowC.projection _ _ _ (some ptr) fresh room budget] at valid
  exact AppendC.bounds len _ (valid.2.2.2 ok) valid.2.1

private theorem normalized (ptr : Nat) (fresh : Option Nat)
    (room : len ≤ cap) (budget : cap ≤ slots 48) :
    let r := reserve len cap ptr fresh
    writes len cap ptr fresh =
      (match r.events with
        | .alloc _ (some _) :: _ => [(16, r.cap)]
        | _ => []) ++ [(0, r.ptr.getD 0)] ++
      (if r.ok then [(8, len + 1)] else []) := by
  unfold writes stores
  cases good : (reserve len cap ptr fresh).ok with
  | false => simp only [good, Bool.false_eq_true, false_and, if_false]
  | true =>
    obtain ⟨lt, inc, _⟩ := guard ptr fresh room budget good
    simp only [good, lt, and_self, if_true, inc]

theorem order (ptr : Nat) (fresh : Option Nat) (room : len ≤ cap) (budget : cap ≤ slots 48) :
    writes len cap ptr fresh =
      if len < cap then [(0, ptr), (8, len + 1)]
      else if cap = slots 48 then [(0, ptr)]
      else match fresh with
        | none => [(0, ptr)]
        | some q => [(16, target cap), (0, q), (8, len + 1)] := by
  rw [normalized ptr fresh room budget]
  simp only [receipt ptr fresh room budget]
  by_cases has : len < cap
  · simp only [if_pos has]
    rfl
  simp only [if_neg has]
  by_cases full : cap = slots 48
  · simp only [if_pos full]
    rfl
  simp only [if_neg full]
  cases fresh <;> rfl

private theorem within (small : cap ≤ 8) : cap < slots 48 :=
  Nat.lt_of_le_of_lt small (by decide)

theorem spare (ptr : Nat) (fresh : Option Nat) (room : len < cap) (small : cap ≤ 8) :
    writes len cap ptr fresh = [(0, ptr), (8, len + 1)] := by
  rw [order ptr fresh (Nat.le_of_lt room) (Nat.le_of_lt (within small)), if_pos room]

theorem refused (ptr : Nat) (small : cap ≤ 8) :
    writes cap cap ptr none = [(0, ptr)] := by
  rw [order ptr none (Nat.le_refl _) (Nat.le_of_lt (within small)),
    if_neg (Nat.lt_irrefl _), if_neg (Nat.ne_of_lt (within small))]

theorem granted (ptr q : Nat) (small : cap ≤ 8) :
    writes cap cap ptr (some q) = [(16, next cap), (0, q), (8, cap + 1)] := by
  have half : cap ≤ slots 48 / 2 := Nat.le_trans small (by decide)
  rw [order ptr (some q) (Nat.le_refl _) (Nat.le_of_lt (within small)),
    if_neg (Nat.lt_irrefl _), if_neg (Nat.ne_of_lt (within small))]
  simp only [target, if_pos half]

theorem controls :
    reserve 0 0 8 (some 64) = ⟨true, 1, some 64, [.alloc 48 (some 64)]⟩ ∧
    reserve 2 2 64 (some 256) =
      ⟨true, 4, some 256, [.alloc 192 (some 256), .copy 64 256 96, .release 64]⟩ ∧
    reserve 2 2 64 none = ⟨false, 2, some 64, [.alloc 192 none]⟩ ∧
    writes 2 2 64 none ≠ [] ∧
    writes 2 2 64 (some 256) ≠ [(0,256), (16,4), (8,3)] ∧
    writes 1 2 64 (some 256) = [(0,64), (8,2)] ∧
    writes 48038396025285291 48038396025285291 64 (some 256) =
      [(16,48038396025285292), (0,256), (8,48038396025285292)] ∧
    writes (slots 48) (slots 48) 64 (some 256) = [(0,64)] := by decide +kernel

run_cmd do
  checkNativeProofAxioms ``receipt
  checkNativeProofAxioms ``append
  checkNativeProofAxioms ``guard
  checkNativeProofAxioms ``order
  checkNativeProofAxioms ``spare
  checkNativeProofAxioms ``refused
  checkNativeProofAxioms ``granted
  checkNativeProofAxioms ``controls

end NativeProof.HeaderGrow
