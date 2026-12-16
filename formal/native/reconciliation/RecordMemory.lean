import ColumnMemory
import Machine

/-!
Caller-owned totals in the Darwin ARM64 reconciliation ABI. A record has
twelve little-endian words. The first word of every wide amount is its
high limb. Word order and byte order are independent choices.
-/
namespace NiuePay.A64.RecordMemory
open NiuePay.Batch ColumnMemory

structure Valid (p : Word) : Prop where
  aligned : p.toNat % 8 = 0
  fits : p.toNat + 96 ≤ 2^64

def slots : List Nat := [0, 8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 88]

theorem slot_iff (k : Nat) : k ∈ slots ↔ k < 96 ∧ k % 8 = 0 := by
  simp [slots]
  omega

/-- Byte offsets in the calling convention, independent of the tagged bank. -/
def field (t : Totals) : Nat → Word
  | 0 => t.m
  | 8 => t.sh
  | 16 => t.sl
  | 24 => t.ch
  | 32 => t.cl
  | 40 => t.wh
  | 48 => t.wl
  | 56 => t.p
  | 64 => t.qh
  | 72 => t.ql
  | 80 => t.ph
  | 88 => t.pl
  | _ => 0

def wordOffset (i : Nat) := i / 8 * 8

def byteAt (t : Totals) (i : Nat) : Byte := lane (field t (wordOffset i)) (i % 8)

def serialize (t : Totals) : List Byte := (List.range 96).map (byteAt t)

theorem serializeSize (t : Totals) : (serialize t).length = 96 := by simp [serialize]

def readTotals (m : Memory) (p : Word) : Option Totals := do
  let get := fun k => read64 m (offset p k)
  return ⟨← get 0, ← get 8, ← get 16, ← get 24, ← get 32, ← get 40,
          ← get 48, ← get 56, ← get 64, ← get 72, ← get 80, ← get 88⟩

/-- All 96 bytes are present in the expected order. -/
structure Represents (m : Memory) (p : Word) (t : Totals) : Prop extends Valid p where
  bytes : ∀ i, i < 96 → m (offset p i) = (serialize t)[i]?

variable {p : Word} {k i : Nat} {m : Memory} {t : Totals}

theorem Valid.address (valid : Valid p) (lt : i < 96) :
    (offset p i).toNat = p.toNat + i := by
  have fits := valid.fits
  rw [offset, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2^64), Nat.mod_eq_of_lt (by omega)]

theorem Valid.word (valid : Valid p) (hk : k ∈ slots) :
    (offset p k).toNat % 8 = 0 ∧ (offset p k).toNat + 8 ≤ p.toNat + 96 ∧
    (offset p k).toNat + 8 ≤ 2^64 := by
  obtain ⟨lt, align⟩ := (slot_iff k).mp hk
  rw [valid.address lt]
  have fits := valid.fits
  have base := valid.aligned
  omega

private theorem nested (valid : Valid p) (hk : k ∈ slots) (lt : i < 8) :
    offset (offset p k) i = offset p (k + i) := by
  obtain ⟨lim, _⟩ := (slot_iff k).mp hk
  have bound := valid.word hk
  rw [← BitVec.toNat_inj, valid.address (by omega : k + i < 96), offset,
      BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64),
      Nat.mod_eq_of_lt (by omega), valid.address lim, Nat.add_assoc]

theorem contentsField (t : Totals) (hk : k ∈ slots) :
    contents t k = .word (field t k) := by
  simp [slots] at hk
  rcases hk with h|h|h|h|h|h|h|h|h|h|h|h <;> subst k <;> rfl

theorem Represents.wordAt (rep : Represents m p t) (hk : k ∈ slots) :
    read64 m (offset p k) = some (field t k) := by
  apply littleEndian
  intro i lt
  obtain ⟨lim, align⟩ := (slot_iff k).mp hk
  have inside : k + i < 96 := by omega
  rw [nested rep.toValid hk lt, rep.bytes _ inside, serialize,
      List.getElem?_map, List.getElem?_range inside]
  change some (byteAt t (k + i)) = _
  rw [byteAt, wordOffset, show (k + i) / 8 * 8 = k by omega, show (k + i) % 8 = i by omega]

theorem Represents.read (rep : Represents m p t) : readTotals m p = some t := by
  unfold readTotals
  dsimp only
  rw [rep.wordAt (by decide : 0 ∈ slots), rep.wordAt (by decide : 8 ∈ slots),
      rep.wordAt (by decide : 16 ∈ slots), rep.wordAt (by decide : 24 ∈ slots),
      rep.wordAt (by decide : 32 ∈ slots), rep.wordAt (by decide : 40 ∈ slots),
      rep.wordAt (by decide : 48 ∈ slots), rep.wordAt (by decide : 56 ∈ slots),
      rep.wordAt (by decide : 64 ∈ slots), rep.wordAt (by decide : 72 ∈ slots),
      rep.wordAt (by decide : 80 ∈ slots), rep.wordAt (by decide : 88 ∈ slots)]
  rfl

/-- Resolve a tagged load of a field to its concrete eight bytes. -/
theorem inputLoad {ctx : Context} {cpu : CPU} {reg : Nat}
    (rep : Represents m p ctx.initial) (caller : reg ≠ 31) (ptr : cpu.x reg = .totals)
    (entry : ctx.row = none) (fresh : cpu.stored = false) (hk : k ∈ slots) :
    load ctx cpu reg k = (read64 m (offset p k)).map Cell.word := by
  simp [load, guard, ptr, caller, entry, fresh, contentsField ctx.initial hk, rep.wordAt hk]

/-- Execute the caller's word stores from left to right. -/
def writeFields (m : Memory) (p : Word) (t : Totals) (order : List Nat) : Memory :=
  order.foldl (fun mem off => write64 mem (offset p off) (field t off)) m

private theorem writeByte (valid : Valid p) (hk : k ∈ slots) (m : Memory) (x : Word)
    (q : Word) :
    write64 m (offset p k) x q =
      if p.toNat ≤ q.toNat ∧ wordOffset (q.toNat - p.toNat) = k
      then some (lane x ((q.toNat - p.toNat) % 8)) else m q := by
  obtain ⟨lim, align⟩ := (slot_iff k).mp hk
  have iff : p.toNat + k ≤ q.toNat ∧ q.toNat < p.toNat + k + 8 ↔
      p.toNat ≤ q.toNat ∧ wordOffset (q.toNat - p.toNat) = k := by
    unfold wordOffset
    omega
  simp only [write64, valid.address lim, iff]
  split
  · rename_i inWord
    unfold wordOffset at inWord
    rw [show q.toNat - (p.toNat + k) = (q.toNat - p.toNat) % 8 by omega]
  · rfl

private theorem writeFieldsAt (valid : Valid p) (m : Memory) (t : Totals)
    (order : List Nat) (ok : ∀ k ∈ order, k ∈ slots) (q : Word) :
    writeFields m p t order q =
      if p.toNat ≤ q.toNat ∧ wordOffset (q.toNat - p.toNat) ∈ order
      then some (byteAt t (q.toNat - p.toNat)) else m q := by
  induction order generalizing m with
  | nil => simp [writeFields]
  | cons k rest ih =>
    have hk := ok k List.mem_cons_self
    have tail : ∀ j ∈ rest, j ∈ slots := fun j hj => ok j (List.mem_cons_of_mem _ hj)
    change writeFields (write64 m (offset p k) (field t k)) p t rest q = _
    rw [ih _ tail, writeByte valid hk]
    by_cases low : p.toNat ≤ q.toNat
    · by_cases written : wordOffset (q.toNat - p.toNat) ∈ rest
      · simp [low, written]
      · by_cases same : wordOffset (q.toNat - p.toNat) = k <;> simp [low, written, same, byteAt]
    · simp [low]

/-- Exact memory image for every permutation. This includes the bytes
outside the record and permits any initial contents of its twelve words. -/
theorem byteImage (valid : Valid p) (m : Memory) (t : Totals)
    {order : List Nat} (perm : order.Perm slots) (q : Word) :
    writeFields m p t order q =
      if p.toNat ≤ q.toNat ∧ q.toNat < p.toNat + 96
      then some (byteAt t (q.toNat - p.toNat)) else m q := by
  have iff : p.toNat ≤ q.toNat ∧ wordOffset (q.toNat - p.toNat) ∈ order ↔
      p.toNat ≤ q.toNat ∧ q.toNat < p.toNat + 96 := by
    rw [perm.mem_iff, slot_iff, wordOffset]
    omega
  simp only [writeFieldsAt valid m t order (fun _ h => perm.mem_iff.mp h), iff]

theorem orderIndependent (valid : Valid p) (m : Memory) (t : Totals)
    {first second : List Nat} (a : first.Perm slots) (b : second.Perm slots) :
    writeFields m p t first = writeFields m p t second := by
  funext q
  rw [byteImage valid m t a, byteImage valid m t b]

theorem orderedWriteback (valid : Valid p) (m : Memory) (t : Totals)
    {order : List Nat} (perm : order.Perm slots) :
    Represents (writeFields m p t order) p t ∧ readTotals (writeFields m p t order) p = some t ∧
    ∀ q, ¬(totalsArea p).contains q → writeFields m p t order q = m q := by
  have rep : Represents (writeFields m p t order) p t := by
    refine ⟨valid, ?_⟩
    intro i bound
    rw [byteImage valid m t perm, valid.address bound, if_pos (by omega),
        Nat.add_sub_cancel_left, serialize, List.getElem?_map, List.getElem?_range bound]
    rfl
  refine ⟨rep, rep.read, ?_⟩
  intro q outside
  change ¬(p.toNat ≤ q.toNat ∧ q.toNat < p.toNat + 96) at outside
  rw [byteImage valid m t perm, if_neg outside]

theorem callerStore {s u : CPU} {reg k : Nat} {v : Cell}
    (caller : reg ≠ 31) (ok : store s reg k v = some u) :
    s.x reg = .totals ∧ k ∈ slots ∧ s.stores k = .unknown ∧
    u.stores = write s.stores k v ∧ u.stored = true := by
  by_cases ready : initialized v = true
  · simp [store, guard, ready, caller] at ok
    split at ok
    · split at ok
      · split at ok
        · rename_i ptr hk _ fresh
          cases ok
          exact ⟨ptr, (slot_iff k).mpr hk, fresh, rfl, rfl⟩
        · cases ok
      · cases ok
    · cases ok
  · simp [store, guard, ready] at ok
    cases ok

private theorem scalarSlot {ctx : Context} {bank : Bank} {t : Totals} {k : Nat}
    (complete : totalsAt ctx bank = some t) (hk : k ∈ slots) :
    scalar ctx (bank k) = some (field t k) := by
  simp only [totalsAt, bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at complete
  obtain ⟨m, hm, sh, hsh, sl, hsl, ch, hch, cl, hcl, wh, hwh, wl, hwl, p, hp,
          qh, hqh, ql, hql, ph, hph, pl, hpl, rfl⟩ := complete
  simp [slots] at hk
  rcases hk with h|h|h|h|h|h|h|h|h|h|h|h <;> subst k <;> simp_all only [field]

private theorem finishSlot {ctx : Context} {s : CPU} {out : Outcome Totals}
    (done : finish ctx s = some (.ret out)) :
    totalsAt ctx s.stores = some out.totals ∨
    s.stored = false ∧ ctx.row = none ∧ ctx.initial = out.totals := by
  simp only [finish, bind, Option.bind_eq_some_iff, Option.pure_def] at done
  obtain ⟨_, _, body⟩ := done
  split at body
  case' h_1 => split at body
  all_goals first | cases body | simp only [Option.bind_some] at body
  all_goals
    split at body
    · simp only [Option.bind_eq_some_iff, Option.some.injEq] at body
      obtain ⟨_, got, _, _, eq⟩ := body
      cases eq
      exact .inl got
    · rename_i clean
      split at body
      · rename_i entry
        simp only [Option.bind_eq_some_iff, Option.some.injEq] at body
        obtain ⟨_, _, eq⟩ := body
        cases eq
        exact .inr ⟨by simpa using clean, by simpa using entry, rfl⟩
      · cases body

/-- Partial correspondence while the machine fills its output bank.
Only the initial entry can return without a writeback. Once a loop starts,
the old caller record need not equal the working accumulator. -/
structure Snapshot (ctx : Context) (cpu : CPU) (m : Memory) (p : Word) : Prop
    extends Valid p where
  untouched : cpu.stored = false → ctx.row = none → Represents m p ctx.initial
  stored : ∀ i, i < 96 → ∀ x, scalar ctx (cpu.stores (wordOffset i)) = some x →
    m (offset p i) = some (lane x (i % 8))

variable {ctx : Context} {cpu next : CPU}

theorem entrySnapshot (rep : Represents m p ctx.initial) (emptyBank : cpu.stores = empty) :
    Snapshot ctx cpu m p := by
  refine ⟨rep.toValid, fun _ _ => rep, ?_⟩
  intro i hi x h
  simp [emptyBank, empty, scalar] at h

theorem headSnapshot (layout : Layout) (n : Lengths) (t : Totals) (j : Word) (r : Row)
    (m : Memory) (valid : Valid p) :
    Snapshot ⟨n, t, some (j, r)⟩ (headFor layout t) m p := by
  refine ⟨valid, ?_, ?_⟩
  · intro _ h
    cases h
  · intro i hi x h
    cases layout <;> simp [headFor, empty, scalar] at h

/-- Follow a scalar caller store, including either constituent of a pair.
The accepted instruction supplies its own alignment, bounds and freshness. -/
theorem acceptedStore (snap : Snapshot ctx cpu m p)
    {reg : Nat} {v : Cell} {x : Word} (caller : reg ≠ 31)
    (ok : store cpu reg k v = some next) (value : scalar ctx v = some x) :
    Snapshot ctx next (write64 m (offset p k) x) p := by
  obtain ⟨_, hk, _, change, dirty⟩ := callerStore caller ok
  refine ⟨snap.toValid, ?_, ?_⟩
  · simp [dirty]
  · intro i hi y read
    rw [change, write] at read
    rw [writeByte snap.toValid hk, snap.toValid.address hi, Nat.add_sub_cancel_left]
    by_cases same : wordOffset i = k
    · simp [same, value] at read
      simp [same, read]
    · simp [same] at read
      simp [same, snap.stored i hi y read]

/-- The two transfers performed by an accepted STP update the caller
snapshot at adjacent offsets. Both payloads come from the incoming bank. -/
theorem acceptedPair (snap : Snapshot ctx cpu m p)
    {a b reg : Nat} {x y : Word} (caller : reg ≠ 31)
    (ok : transfer ctx cpu (.pair false a b reg k) = some next)
    (first : scalar ctx (cpu.x a) = some x) (second : scalar ctx (cpu.x b) = some y) :
    Snapshot ctx next (write64 (write64 m (offset p k) x) (offset p (k + 8)) y) p := by
  simp only [transfer, bind, Option.bind_eq_some_iff] at ok
  obtain ⟨_, one, two⟩ := ok
  exact acceptedStore (acceptedStore snap caller one first) caller two second

/-- Control, arithmetic and private-frame changes can be interleaved with
caller stores as long as they leave the bank and the caller bytes alone. -/
theorem Snapshot.preserve (snap : Snapshot ctx cpu m p) {m' : Memory}
    (bank : next.stores = cpu.stores) (dirty : next.stored = cpu.stored)
    (same : ∀ q, (totalsArea p).contains q → m' q = m q) : Snapshot ctx next m' p := by
  have localEq : ∀ i, i < 96 → m' (offset p i) = m (offset p i) := by
    intro i hi
    apply same
    change p.toNat ≤ (offset p i).toNat ∧ (offset p i).toNat < p.toNat + 96
    rw [snap.toValid.address hi]
    omega
  refine ⟨snap.toValid, ?_, ?_⟩
  · intro clean entry
    refine ⟨snap.toValid, ?_⟩
    intro i hi
    exact (localEq i hi).trans ((snap.untouched (dirty.symm.trans clean) entry).bytes i hi)
  · intro i hi x read
    rw [bank] at read
    exact (localEq i hi).trans (snap.stored i hi x read)

theorem bankReadback (snap : Snapshot ctx cpu m p)
    (complete : totalsAt ctx cpu.stores = some t) : Represents m p t := by
  refine ⟨snap.toValid, ?_⟩
  intro i hi
  have slot : wordOffset i ∈ slots := by rw [slot_iff, wordOffset]; omega
  rw [snap.stored i hi _ (scalarSlot complete slot), serialize,
      List.getElem?_map, List.getElem?_range hi]
  rfl

/-- Covers successful and refused rows, invalid shapes, and empty input.
In particular a stale partial bank cannot justify a complete physical return. -/
theorem finishReadback (snap : Snapshot ctx cpu m p) {out : Outcome Totals}
    (done : finish ctx cpu = some (.ret out)) :
    Represents m p out.totals ∧ readTotals m p = some out.totals := by
  have rep : Represents m p out.totals := by
    rcases finishSlot done with complete | ⟨clean, entry, initial⟩
    · exact bankReadback snap complete
    · rw [← initial]
      exact snap.untouched clean entry
  exact ⟨rep, rep.read⟩

-- Distinct byte values exercise both the per-word endianness and field order.
private def pattern : Totals :=
  ⟨0x0706050403020100, 0x0f0e0d0c0b0a0908, 0x1716151413121110, 0x1f1e1d1c1b1a1918,
   0x2726252423222120, 0x2f2e2d2c2b2a2928, 0x3736353433323130, 0x3f3e3d3c3b3a3938,
   0x4746454443424140, 0x4f4e4d4c4b4a4948, 0x5756555453525150, 0x5f5e5d5c5b5a5958⟩

example : serialize pattern = (List.range 96).map (BitVec.ofNat 8) := by rfl
example : readTotals (fun q => some (q.extractLsb' 0 8)) 0x1000 = some pattern := by rfl
example : readTotals (fun q => if q == 0x105f then none else some 0) 0x1000 = none := by rfl
example : Valid 0xffffffffffffffa0 := ⟨by decide, by decide⟩
example : ¬Valid 0xffffffffffffffa8 := fun h => (by decide : ¬((0xffffffffffffffa8 : Word).toNat +
    96 ≤ 2^64)) h.fits
example (ctx : Context) : transfer ctx abi (.pair false 19 20 0 88) = none := by rfl

#print axioms inputLoad
#print axioms orderedWriteback
#print axioms acceptedStore
#print axioms acceptedPair
#print axioms finishReadback
end NiuePay.A64.RecordMemory
