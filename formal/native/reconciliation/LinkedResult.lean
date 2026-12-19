import LinkedClosure

/-!
The success path transfers all twelve ledger words to the Rust result.
X19 holds the caller's hidden result pointer and SP points at the ledger.
The output may be uninitialized. Read the six load pairs before applying
the six store pairs in their actual order, including the out-of-order
pair at output byte offset 64.
-/
namespace NiuePay.A64.Residual.Transfer
open NiuePay.Batch Bytes Stores
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

-- Totals is used as a carrier of twelve consecutive words. Rust exposes
-- low before high and places both receipt counts after the first four pairs.
def tuple (t : Totals) : Totals :=
  ⟨t.sl, t.sh, t.cl, t.ch, t.wl, t.wh, t.ql, t.qh, t.m, t.p, t.pl, t.ph⟩

def order := [0,1,2,3,4,5,8,9,6,7,10,11]

def writes (t : Totals) : Log := order.map fun j => ⟨j, Entry.opening (tuple t) j⟩

abbrev Bank := Nat → Option Word

def put (x : Bank) (r : Nat) (v : Word) : Bank :=
  fun j => if r == j then some v else x j

-- LDP on SP with a nonnegative, scaled pair offset. No writeback.
def loads {α : Type} (rd : Nat → Option Word) (next : Bank → Option α) : List Nat → Bank → Option α
  | [], x => next x
  | w::ws, x => do
    let a := w % 32
    let b := w / 1024 % 32
    let k := w / 32768 % 64
    guard (w &&& 0xffe003e0 = 0xa94003e0 ∧ a ≠ b ∧ a < 31 ∧ b < 31)
    let lo ← rd k
    let hi ← rd (k+1)
    loads rd next ws (put (put x a lo) b hi)

-- STP uses X19 throughout. An uninitialized source register is an error.
def stores (x : Bank) : List Nat → Option Log
  | [] => some []
  | w::ws => do
    guard (w &&& 0xffe003e0 = 0xa9000260)
    let k := w / 32768 % 64
    let lo ← x (w % 32)
    let hi ← x (w / 1024 % 32)
    return ⟨k,lo⟩ :: ⟨k+1,hi⟩ :: (← stores x ws)

def transfer (rd : Nat → Option Word) : Option Log :=
  loads rd (fun x => stores x ((Mach.closureWords.drop 267).take 6))
    ((Mach.closureWords.drop 261).take 6) (fun _ => none)

theorem decoded (rd : Nat → Option Word) :
    transfer rd = (do
      let m ← rd 0
      let sh ← rd 1
      let sl ← rd 2
      let ch ← rd 3
      let cl ← rd 4
      let wh ← rd 5
      let wl ← rd 6
      let p ← rd 7
      let qh ← rd 8
      let ql ← rd 9
      let ph ← rd 10
      let pl ← rd 11
      return writes ⟨m,sh,sl,ch,cl,wh,wl,p,qh,ql,ph,pl⟩) := by
  rfl

variable {m : Memory} {base dest : Word} {t : Totals}

theorem read (initial : RecordAt m base t) :
    transfer (readWord m base) = some (writes t) := by
  have word (j : Nat) (hj : j < 12) :
      readWord m base j = some (Entry.opening t j) :=
    littleEndian _ _ fun k hk => initial.bytes j k hj hk
  rw [decoded, word 0 (by decide), word 1 (by decide), word 2 (by decide),
      word 3 (by decide), word 4 (by decide), word 5 (by decide), word 6 (by decide),
      word 7 (by decide), word 8 (by decide), word 9 (by decide), word 10 (by decide),
      word 11 (by decide)]
  rfl

private theorem offset (fit : dest.toNat + 96 ≤ 2^64) (i : Nat) (hi : i < 12) :
    (slotAddress dest i).toNat = dest.toNat + 8*i := by
  rw [slotAddress, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 8*i < 2^64 by omega), Nat.mod_eq_of_lt (by omega)]

-- The store lemma also works when the output memory has no prior value.
private theorem covers (fit : dest.toNat + 96 ≤ 2^64) (s : Totals) (js : List Nat)
    (small : ∀ j ∈ js, j < 12) (j k : Nat) (hj : j < 12) (hk : k < 8) :
    flush m dest (js.map fun i => ⟨i, Entry.opening s i⟩) (Stores.address dest j k) =
      if j ∈ js then some (lane (Entry.opening s j) k) else m (Stores.address dest j k) := by
  induction js generalizing m with
  | nil => rw [if_neg (by simp)]; rfl
  | cons i rest ih =>
    have hi := small i (by simp)
    have slot := offset fit i hi
    rw [List.map_cons, show ∀ a as, flush m dest (a::as) = flush (store dest m a) dest as
      from fun _ _ => rfl, ih (fun n h => small n (List.mem_cons_of_mem i h))]
    by_cases member : j ∈ rest
    · simp only [List.mem_cons, member, or_true, if_true]
    · rw [if_neg member, store]
      simp only [List.mem_cons, member, or_false, slot, addressNat fit j k hj hk]
      by_cases same : j = i
      · subst i
        rw [if_pos (by omega), Nat.add_sub_cancel_left, if_pos rfl]
      · rw [if_neg (by omega), if_neg same]

private theorem framed (fit : dest.toNat + 96 ≤ 2^64) (xs : Log)
    (small : ∀ v ∈ xs, v.slot < 12) : Framed dest m (flush m dest xs) := by
  intro p out
  unfold outside at out
  induction xs generalizing m with
  | nil => rfl
  | cons v rest ih =>
    have hv := small v (by simp)
    have slot := offset fit v.slot hv
    change flush (store dest m v) dest rest p = _
    rw [ih (fun x h => small x (List.mem_cons_of_mem v h)), store, slot, if_neg (by omega)]

def copy (m : Memory) (base dest : Word) : Option Memory := do
  return flush m dest (← transfer (readWord m base))

theorem output (initial : RecordAt m base t)
    (fit : dest.toNat + 96 ≤ 2^64) (aligned : dest.toNat % 8 = 0) :
    ∃ after, copy m base dest = some after ∧ Framed dest m after ∧
      RecordAt after dest (tuple t) ∧ readTotals after dest = some (tuple t) := by
  have perm : order.Perm (List.range 12) := by decide
  have small : ∀ i ∈ order, i < 12 := fun i h => List.mem_range.mp (perm.mem_iff.mp h)
  have result : RecordAt (flush m dest (writes t)) dest (tuple t) := by
    refine ⟨fit, aligned, ?_⟩
    intro j k hj hk
    rw [writes, covers fit _ _ small _ _ hj hk, if_pos (perm.mem_iff.mpr (List.mem_range.mpr hj))]
  refine ⟨_, ?_, framed fit _ ?_, result, readback result⟩
  · unfold copy
    rw [read initial]
    rfl
  · intro v h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    exact small j hj

#print axioms decoded
#print axioms read
#print axioms output
end NiuePay.A64.Residual.Transfer
