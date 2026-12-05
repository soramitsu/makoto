import Std

/-! Algebraic conditions used by the bootstrap native loop optimizations.
    The recognizer, C pointer model, dispatcher and emitted machine code are trusted. -/
namespace Makoto.NativeLoops

/-- The scalar loop guard bounds both the affine subscript and its intermediate sum. -/
theorem affine_in_range {i offset limit len : Nat}
    (hi : i < limit) (ho : offset ≤ len) (hl : limit ≤ len - offset) :
    offset + i < len := by omega

/-- A complete window permits each access and the full stride without wraparound.
    Advancing the cursor preserves the guard for the next subtraction. -/
theorem window_in_range {pos limit len width offset : Nat}
    (hp : pos ≤ limit) (hl : limit ≤ len) (hw : width ≤ limit - pos) (ho : offset < width) :
    pos + offset < len ∧ pos + width ≤ limit := by omega

/-- A forward copy into a lower address or a backward copy into a higher address
    leaves every future source element untouched by the current store. -/
theorem copy_preserves_future {α : Type} (memory : Nat → α) (src dst i j : Nat)
    (order : (dst ≤ src ∧ i < j) ∨ (src ≤ dst ∧ j < i)) :
    (if src + j = dst + i then memory (src + i) else memory (src + j)) = memory (src + j) := by
  have different : src + j ≠ dst + i := by omega
  simp [different]

/-! The interprocedural copy optimization holds two live loans until a
checksum consumes the write or a barrier commits it. The following model
compares a scalar copy followed by a read of the destination with a single
pass reading the immutable input. The compiler must establish loan lifetimes,
disjointness, absence of intervening observations and representable offsets. -/
namespace Suffix

variable {Byte State : Type}

def read (m : Nat → Byte) (atByte : Nat) : Nat → List Byte
  | 0 => []
  | n + 1 => m atByte :: read m (atByte + 1) n

def put (m : Nat → Byte) (d : Nat) (b : Byte) : Nat → Byte :=
  fun i => if i = d then b else m i

def copy (m : Nat → Byte) (s d : Nat) : Nat → (Nat → Byte)
  | 0 => m
  | n + 1 => copy (put m d (m s)) (s + 1) (d + 1) n

/-- Snapshot semantics of memmove from a contiguous range in the same memory. -/
def move (m : Nat → Byte) (src dst count : Nat) : Nat → Byte :=
  fun i => if dst ≤ i ∧ i < dst + count then m (src + (i - dst)) else m i

/-- Moving a range with a pending suffix right by at most its prefix length
overwrites every old suffix byte. Move the prefix now and write the suffix
from its live source at its final address. The guarded disjointness preserves
that source through the prefix move. Equality holds at every memory address. -/
theorem relocate_suffix (m : Nat → Byte) (src start pre n shift : Nat)
    (covered : shift ≤ pre)
    (live : src + n ≤ start + shift ∨ start + shift + pre + n ≤ src) :
    move (move m src (start + pre) n) start (start + shift) (pre + n) =
      move (move m start (start + shift) pre) src (start + shift + pre) n := by
  funext i
  simp only [move]
  repeat' split
  all_goals first | rfl | omega | (congr 1 <;> omega)

private theorem split (m : Nat → Byte) (a k n : Nat) :
    read m a (k + n) = read m a k ++ read m (a + k) n := by
  induction k generalizing a with
  | zero => simp [read]
  | succ k ih =>
    rw [Nat.succ_add, read, read, ih, List.cons_append]
    rw [show a + 1 + k = a + Nat.succ k by omega]

private theorem outside (m : Nat → Byte) (s d n i : Nat) (h : i < d ∨ d + n ≤ i) :
    copy m s d n i = m i := by
  induction n generalizing m s d with
  | zero => rfl
  | succ n ih =>
    rw [copy, ih _ _ _ (by omega), put, if_neg (by omega)]

private theorem same_read (m m' : Nat → Byte) (a n : Nat)
    (h : ∀ i, a ≤ i → i < a + n → m i = m' i) :
    read m a n = read m' a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [read, read, h a (by omega) (by omega), ih _ (by
      intro i lo hi
      exact h i (by omega) (by omega))]

private theorem copied (m : Nat → Byte) (s d n : Nat) (h : s + n ≤ d ∨ d + n ≤ s) :
    read (copy m s d n) d n = read m s n := by
  induction n generalizing m s d with
  | zero => rfl
  | succ n ih =>
    rw [copy, read, outside _ _ _ _ _ (by omega), ih _ _ _ (by omega), read]
    simp only [put, if_true, List.cons.injEq, true_and]
    apply same_read
    intro i lo hi
    exact if_neg (by omega)

/-- The checksum may start before the destination. Feeding those existing
bytes into the initial state and then folding the immutable source gives the
same state as reading the whole interval after the copy. The bytes outside
the copy, including the prefix, retain their previous values. -/
theorem copy_then_checksum (step : State → Byte → State) (seed : State)
    (m : Nat → Byte) (s start pre n : Nat)
    (disjoint : s + n ≤ start + pre ∨ start + pre + n ≤ s) :
    let after := copy m s (start + pre) n
    (read after start (pre + n)).foldl step seed =
      (read m s n).foldl step ((read m start pre).foldl step seed) ∧
    (∀ i, i < start + pre ∨ start + pre + n ≤ i → after i = m i) := by
  dsimp only
  refine ⟨?_, outside m s (start + pre) n⟩
  rw [split, copied _ _ _ _ disjoint, List.foldl_append]
  have unchanged : read (copy m s (start + pre) n) start pre = read m start pre := by
    apply same_read
    exact fun i _ hi => outside _ _ _ _ i (.inl hi)
  rw [unchanged]

end Suffix

/-- Starting element of chunk k in the synchronous parallel loop. -/
def first (count chunks k : Nat) : Nat :=
  k * (count / chunks) + min k (count % chunks)

/-- Each chunk ends at exactly the next chunk's start. -/
theorem adjacent (count chunks k : Nat) :
    first count chunks (k + 1) = first count chunks k +
      (count / chunks + if k < count % chunks then 1 else 0) := by
  simp only [first, Nat.add_mul, Nat.one_mul]
  split <;> omega

/-- Together, the consecutive chunks begin at zero and cover every element. -/
theorem covers (count chunks : Nat) (hc : 0 < chunks) :
    first count chunks 0 = 0 ∧ first count chunks chunks = count := by
  have hr := Nat.mod_lt count hc
  simp [first, Nat.min_eq_right (Nat.le_of_lt hr), Nat.div_add_mod]

/-- The indices actually visited by worker k in the quotient/remainder dispatcher. -/
def chunkIndices (count chunks k : Nat) : List Nat :=
  List.range' (first count chunks k) (count / chunks + if k < count % chunks then 1 else 0)

private theorem chunkPrefix (count chunks k : Nat) :
    (List.range k).flatMap (chunkIndices count chunks) = List.range' 0 (first count chunks k) := by
  induction k with
  | zero => simp [first]
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, ih, List.flatMap_singleton, adjacent]
    simpa only [chunkIndices, Nat.zero_add] using
      (List.range'_append_1 (s := 0) (m := first count chunks k)
        (n := count / chunks + if k < count % chunks then 1 else 0))

/-- Calling every worker exactly once visits each scalar index exactly once, even if
    the count has a remainder or a worker gets an empty slice. -/
theorem dispatched_indices {count chunks : Nat} (hc : 0 < chunks) {workers : List Nat}
    (once : workers.Perm (List.range chunks)) :
    (workers.flatMap (chunkIndices count chunks)).Perm (List.range count) := by
  have span := chunkPrefix count chunks chunks
  rw [(covers count chunks hc).2, ← List.range_eq_range'] at span
  exact span ▸ once.flatMap_right (chunkIndices count chunks)

/-- An iteration can read its own old value and invariant data captured in f. -/
def step {α : Type} (f : Nat → α → α) (a : Nat → α) (i : Nat) : Nat → α :=
  fun k => if k = i then f k (a k) else a k

theorem commute {α : Type} (f : Nat → α → α) (a : Nat → α) (i j : Nat) :
    step f (step f a i) j = step f (step f a j) i := by
  funext k
  simp only [step]
  split <;> split <;> rfl

/-- Every scheduling permutation yields the sequential result for these maps. -/
theorem order_independent {α : Type} (f : Nat → α → α)
    {xs ys : List Nat} (p : xs.Perm ys) (a : Nat → α) :
    xs.foldl (step f) a = ys.foldl (step f) a := by
  induction p generalizing a with
  | nil => rfl
  | cons _ _ ih => exact ih _
  | swap x y l => simp only [List.foldl_cons]; rw [commute f a y x]
  | trans _ _ ih₁ ih₂ => exact (ih₁ a).trans (ih₂ a)

/-- Any interleaving of the dispatched indices gives the same whole memory as the scalar map. -/
theorem dispatch_equivalent {α : Type} (f : Nat → α → α) (a : Nat → α)
    {count chunks : Nat} (hc : 0 < chunks) {workers schedule : List Nat}
    (once : workers.Perm (List.range chunks))
    (interleaving : schedule.Perm (workers.flatMap (chunkIndices count chunks))) :
    schedule.foldl (step f) a = (List.range count).foldl (step f) a :=
  order_independent f (interleaving.trans (dispatched_indices hc once)) a

namespace MultiMap

variable {α : Type} {arity count : Nat}

/-- Each input may equal the destination or be disjoint from it. Inputs may
    overlap each other arbitrarily. Addresses count equally sized elements. -/
def Independent (dst : Nat) (src : Fin arity → Nat) (len : Nat) : Prop :=
  ∀ k, src k = dst ∨ src k + len ≤ dst ∨ dst + len ≤ src k

/-- For aligned addresses and a representable byte count, compare byte
    distances as in the emitted guard. No pointer end address is needed. -/
theorem of_byte_guard {dst width : Nat} {src : Fin arity → Nat} (hw : 0 < width)
    (guard : ∀ k, let d := dst * width
                  let s := src k * width
                  d = s ∨ count * width ≤ (if d > s then d - s else s - d)) :
    Independent dst src count := by
  intro k
  rcases guard k with same | apart
  · exact Or.inl (Nat.mul_right_cancel hw same.symm)
  · right
    rw [← Nat.mul_le_mul_right_iff hw, ← Nat.mul_le_mul_right_iff (n := dst + count) hw,
      Nat.add_mul, Nat.add_mul]
    split at apart <;> omega

/-- Read every operand from the same memory before storing this iteration's
    result. The total function can also capture loop-invariant arguments. -/
def step (dst : Nat) (src : Fin arity → Nat) (f : Fin count → (Fin arity → α) → α)
    (mem : Nat → α) (i : Fin count) : Nat → α :=
  fun a => if a = dst + i.val then f i (fun k => mem (src k + i.val)) else mem a

/-- A store leaves all operands of every other iteration untouched. -/
theorem preserves_reads {dst : Nat} {src : Fin arity → Nat} (h : Independent dst src count)
    (f : Fin count → (Fin arity → α) → α) (mem : Nat → α) {i j : Fin count} (hne : i ≠ j) :
    (fun k => step dst src f mem i (src k + j.val)) = (fun k => mem (src k + j.val)) := by
  funext k
  have separate : src k + j.val ≠ dst + i.val := by
    rcases h k with eq | below | above <;> omega
  simp [step, separate]

theorem commute {dst : Nat} {src : Fin arity → Nat} (h : Independent dst src count)
    (f : Fin count → (Fin arity → α) → α) (mem : Nat → α) (i j : Fin count) :
    step dst src f (step dst src f mem i) j = step dst src f (step dst src f mem j) i := by
  by_cases heq : i = j
  · subst j
    rfl
  have hi := preserves_reads h f mem heq
  have hj := preserves_reads h f mem (Ne.symm heq)
  funext a
  simp only [step] at hi hj ⊢
  rw [hi, hj]
  split <;> split <;> first | rfl | omega

/-- Under the per-input guard, every schedule that permutes the scalar
    iterations has the same result on the entire memory. -/
theorem order_independent {dst : Nat} {src : Fin arity → Nat} (h : Independent dst src count)
    (f : Fin count → (Fin arity → α) → α) {xs ys : List (Fin count)} (p : xs.Perm ys)
    (mem : Nat → α) :
    xs.foldl (step dst src f) mem = ys.foldl (step dst src f) mem := by
  induction p generalizing mem with
  | nil => rfl
  | cons _ _ ih => exact ih _
  | swap x y l =>
    simp only [List.foldl_cons]
    rw [commute h f mem y x]
  | trans _ _ ih₁ ih₂ => exact (ih₁ mem).trans (ih₂ mem)

/-- Compute every lane's address and value from one snapshot, then commit
    those stores to the current memory. A block can have any width. -/
def batch (dst : Nat) (src : Fin arity → Nat) (f : Fin count → (Fin arity → α) → α)
    (lanes : List (Fin count)) (snapshot current : Nat → α) : Nat → α :=
  let writes := lanes.map fun i => (dst + i.val, f i (fun k => snapshot (src k + i.val)))
  writes.foldl (fun m w a => if a = w.1 then w.2 else m a) current

/-- Interleaving independent computations on one core can move all reads
    ahead of all stores. Each remaining lane still sees its original inputs.
    Distinct lanes matter when an input coincides with the destination. -/
theorem batch_eq_sequential {dst : Nat} {src : Fin arity → Nat} (h : Independent dst src count)
    (f : Fin count → (Fin arity → α) → α) {lanes : List (Fin count)} (unique : lanes.Nodup)
    (mem : Nat → α) :
    batch dst src f lanes mem mem = lanes.foldl (step dst src f) mem := by
  suffices aux : ∀ current : Nat → α,
      (∀ i ∈ lanes, (fun k => mem (src k + i.val)) = (fun k => current (src k + i.val))) →
      batch dst src f lanes mem current = lanes.foldl (step dst src f) current from
    aux mem (fun _ _ => rfl)
  induction lanes with
  | nil => intros; rfl
  | cons i rest ih =>
    intro current reads
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp unique
    simp only [batch, List.map_cons, List.foldl_cons]
    rw [reads i (by simp)]
    apply ih tail (step dst src f current i)
    intro j hj
    have distinct : i ≠ j := by
      intro eq
      exact fresh (eq.symm ▸ hj)
    rw [preserves_reads h f current distinct]
    exact reads j (List.mem_cons_of_mem i hj)

end MultiMap

/-- When copying preserves the input stream, a simultaneous copy and checksum
    compute exactly the two independent folds over those same input elements. -/
theorem fused_folds {α β γ : Type} (copy : β → α → β) (checksum : γ → α → γ)
    (xs : List α) (dst : β) (seed : γ) :
    xs.foldl (fun state x => (copy state.1 x, checksum state.2 x)) (dst, seed) =
      (xs.foldl copy dst, xs.foldl checksum seed) := by
  induction xs generalizing dst seed with
  | nil => rfl
  | cons x tail ih => exact ih (copy dst x) (checksum seed x)

/-- A control path may return or fault without demanding its immutable-input
    predicate, or continue according to the Boolean returned at a call site. -/
inductive PredicateFlow (ε α : Type) where
  | stop (outcome : Except ε α)
  | demand (whenFalse whenTrue : PredicateFlow ε α)

namespace PredicateFlow

def original (predicate : Except ε Bool) : PredicateFlow ε α → Except ε α
  | .stop result => result
  | .demand no yes =>
    match predicate with
    | .error err => .error err
    | .ok false => original predicate no
    | .ok true => original predicate yes

def memoized (predicate : Except ε Bool) (slot : Option Bool) : PredicateFlow ε α → Except ε α
  | .stop result => result
  | .demand no yes =>
    match slot with
    | some false => memoized predicate (some false) no
    | some true => memoized predicate (some true) yes
    | none =>
      match predicate with
      | .error err => .error err
      | .ok false => memoized predicate (some false) no
      | .ok true => memoized predicate (some true) yes

/-- For one fixed immutable input, a successful stored answer selects exactly
    the original continuation. An empty slot takes the first demanded fault at
    its call site. Any earlier stop, including an unrelated fault, wins. -/
theorem equivalent (predicate : Except ε Bool) (path : PredicateFlow ε α) (slot : Option Bool)
    (sound : ∀ b, slot = some b → predicate = .ok b) :
    memoized predicate slot path = original predicate path := by
  induction path generalizing predicate slot with
  | stop => rfl
  | demand no yes ihNo ihYes =>
    cases slot with
    | none =>
      cases h : predicate with
      | error err => rfl
      | ok b =>
        cases b <;> simp only [original, memoized]
        · apply ihNo; simp
        · apply ihYes; simp
    | some b =>
      have h := sound b rfl
      cases b <;> simp [original, memoized, h]
      · apply ihNo; simp
      · apply ihYes; simp

end PredicateFlow

private def highBits : BitVec 64 := 0x8080808080808080

/-- A zero bit in an OR reduction rules out a hit at that bit in every word,
    including when the input words are differences from a repeated byte. -/
theorem scan_or_words (words : List (BitVec 64)) (word : BitVec 64) (bit : Nat)
    (member : word ∈ words) (clear : (words.foldr (· ||| ·) 0).getLsbD bit = false) :
    word.getLsbD bit = false := by
  induction words with
  | nil => simp at member
  | cons head rest ih =>
    simp only [List.foldr_cons, BitVec.getLsbD_or, Bool.or_eq_false_iff] at clear
    rcases List.mem_cons.mp member with rfl | later
    · exact clear.1
    · exact ih later clear.2

/-- A set bit in an AND reduction proves the corresponding bit in every
    input word is set, for scans that stop on low bytes. -/
theorem scan_and_words (words : List (BitVec 64)) (word : BitVec 64) (bit : Nat)
    (member : word ∈ words) (set : (words.foldr (· &&& ·) (~~~0)).getLsbD bit = true) :
    word.getLsbD bit = true := by
  induction words with
  | nil => simp at member
  | cons head rest ih =>
    simp only [List.foldr_cons, BitVec.getLsbD_and, Bool.and_eq_true] at set
    rcases List.mem_cons.mp member with rfl | later
    · exact set.1
    · exact ih later set.2

private theorem mask_bit : ∀ i : Fin 8, highBits.getLsbD (8 * i.val + 7) = true := by decide

/-- The word test used for an unsigned byte >= 128 proves that every byte
    in both words takes the untaken arm. -/
theorem scan_low (a b : BitVec 64) (h : (a ||| b) &&& highBits = 0) (i : Fin 8) :
    a.getLsbD (8 * i.val + 7) = false ∧ b.getLsbD (8 * i.val + 7) = false := by
  have bit := congrArg (fun w : BitVec 64 => w.getLsbD (8 * i.val + 7)) h
  simpa [mask_bit] using bit

/-- The complementary mask proves that each byte has its high bit set. -/
theorem scan_high (a b : BitVec 64) (h : (~~~(a &&& b)) &&& highBits = 0) (i : Fin 8) :
    a.getLsbD (8 * i.val + 7) = true ∧ b.getLsbD (8 * i.val + 7) = true := by
  have bit := congrArg (fun w : BitVec 64 => w.getLsbD (8 * i.val + 7)) h
  have hr : 8 * i.val + 7 < 64 := by omega
  have mask := mask_bit i
  simp [hr] at mask
  simpa [mask, hr] using bit

/-- A zero difference mask proves both words equal the replicated byte. -/
theorem scan_equal (a b k : BitVec 64) (h : (a ^^^ k) ||| (b ^^^ k) = 0) :
    a = k ∧ b = k := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i _
  all_goals
    have bit := congrArg (fun w : BitVec 64 => w.getLsbD i) h
    cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> cases hk : k.getLsbD i <;>
      simp_all

end Makoto.NativeLoops
