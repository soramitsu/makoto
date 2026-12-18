import LocalCEntryLayout

/-!
The table invariant records facts about the array, owners and bytes in
the initial heap. A bucket is selected by hashing the input bytes. The
same proof covers populated buckets and the four zero descriptors at
startup. Only live entries require readable key descriptors. No value
descriptor and no unused capacity slot is read during lookup.
-/
namespace NativeProof.LocalCEntry
open LocalCFrame (Byte Memory Visible)
open LocalCMove (Public Readable)
open LocalCCandidate (metadata entry)
open LocalCDecision (data)
open LocalCLookup (Free Key Entry Tail)
open LocalCSearch (Outside)
open LocalCAggregate (publicWord sliceLive)
open LocalCHash (bucket)

attribute [local irreducible] LocalCImages.scalar LocalCHash.selected LocalCDecision.data

def cell (i : Nat) := 64 + i*24
def chain (i : Nat) := 256 + i*152
def image (m : Memory) (i : Nat) := metadata m (cell i)
def address (m : Memory) (i j : Nat) := entry (image m i).ptr j

structure Resident (v : Visible) (m : Memory) (a : Nat) : Prop where
  visible : Public v a 24
  live : Readable m a 24
  length : (metadata m a).len ≤ 8
  exactCap : (metadata m a).len = (metadata m a).cap
  heap : 864 ≤ (metadata m a).ptr ∨
    ((metadata m a).ptr = 0 ∧ (metadata m a).len = 0)
  bound : (metadata m a).ptr + (metadata m a).len < 2^64
  exposed : Public v (metadata m a).ptr (metadata m a).len
  content : Readable m (metadata m a).ptr (metadata m a).len

structure Bucket (v : Visible) (m : Memory) (i : Nat) : Prop where
  table : Readable m (cell i) 24
  owner : Readable m (chain i) 24
  length : (metadata m (chain i)).len = (image m i).len
  capacity : (metadata m (chain i)).cap = (image m i).cap
  size : (image m i).len ≤ (image m i).cap
  limit : (image m i).cap ≤ 8
  heap : 0 < (image m i).len → 864 ≤ (image m i).ptr
  aligned : (image m i).ptr % 8 = 0
  endAddr : (image m i).ptr + (image m i).len*48 < 2^64
  keys : ∀ j, j < (image m i).len → Resident v m (address m i j)

def All (v : Visible) (m : Memory) := ∀ i, i < 4 → Bucket v m i

-- The capacity test in the harness can fail on an insertion into a
-- full chain with capacity above four. A replacement requires no growth.
def Available (m : Memory) (insert : Nat) (bs : List Byte) :=
  let i := (bucket bs).val
  let h := image m i
  insert ≠ 0 → h.len = h.cap → 4 < h.cap →
    ∃ j, j < h.len ∧ data m (address m i j) = bs

def Fits (m : Memory) (insert : Nat) :=
  insert ≠ 0 → (∀ j, j < (x.info m).len →
    ¬ (data m (entry (x.info m).ptr j) = data m x.scan.q)) →
    (x.info m).len = (x.info m).cap → (x.info m).cap ≤ 4

variable {v : Visible} {m : Memory} {ptr insert a n i j : Nat} {bs : List Byte}

theorem Bucket.resident (b : Bucket v m i) (reached : j < (image m i).len) :
    Key v m x (address m i j) := by
  have r := b.keys j reached
  have bound := b.endAddr
  have base := b.heap (Nat.lt_of_le_of_lt (Nat.zero_le j) reached)
  have aligned := b.aligned
  have location : 864 ≤ address m i j ∧ address m i j % 8 = 0 ∧
      address m i j + 24 < 2^64 := by
    unfold address entry
    omega
  have ptr := r.heap
  have fields := outside (n := 24) (Or.inl (Nat.le_trans (by decide) location.1))
  have payload := outside (a := (metadata m (address m i j)).ptr)
    (n := (metadata m (address m i j)).len) (by omega)
  exact ⟨⟨⟨by omega,location.2.1,location.2.2,r.live,
    ⟨r.length,r.exactCap,by omega⟩⟩,r.visible,⟨r.bound,r.content⟩,r.exposed,
    fields.2,payload.2⟩,fields.1,payload.1⟩

theorem Input.tables (key : Input v m ptr insert bs) (idx : i < 4) (b : Bucket v m i) :
    LocalCHash.Tables v m x.hash x.storage i := by
  have head : cell i + 24 ≤ 864 := by unfold cell; omega
  have own : chain i + 24 ≤ 864 := by unfold chain; omega
  have lo : 256 ≤ chain i := by unfold chain; omega
  have lt := (outside (n := 8) (a := chain i+8) (.inl (by omega))).1
  have ct := (outside (n := 8) (a := chain i+16) (.inl (by omega))).1
  have free : LocalCHash.Apart x.hash x.storage (cell i) 24 := by
    simp only [LocalCHash.Apart,LocalCHash.Outside,LocalCHash.Separate,x,cell]
    omega
  refine ⟨⟨⟨by decide,by decide,by decide⟩,⟨by decide,by decide,by decide⟩,
    visible key.pub (by decide),writable key.space (by decide),?_⟩,
    ⟨by decide,by decide,by decide⟩,visible key.pub head,b.table,free,?_,?_,lt.1,ct.1,
    by decide,visible key.pub (by decide),writable key.space (by decide),?_,lt.2,ct.2⟩
  · simp only [LocalCHash.Outside,LocalCHash.Separate]; decide
  · exact (publicWord (visible key.pub (by omega : chain i + 8 + 8 ≤ 864))
      (sliceLive b.owner (by decide))).trans (congrArg some b.length)
  · exact (publicWord (visible key.pub (by omega : chain i + 16 + 8 ≤ 864))
      (sliceLive b.owner (by decide))).trans (congrArg some b.capacity)
  · simp only [LocalCHash.Apart,LocalCHash.Outside,LocalCHash.Separate]; decide

theorem Input.entry (key : Input v m ptr insert bs) (b : Bucket v m (x.slot m)) :
    Entry v m x := by
  refine ⟨key.hash,key.tables (index m) b,key.query,fun _ reached => b.resident reached,
    Nat.le_trans b.size b.limit,?_,?_,?_,?_,visible key.pub (by decide),
    visible key.pub (by decide),writable key.space (by decide),writable key.space (by decide),
    ?_,?_,by decide,by decide,by decide⟩
  · simp only [Outside,LocalCHash.Separate,LocalCAggregate.Separate]; decide
  · exact (outside (a := x.ptr m+8) (n := 8)
      (.inl (Nat.le_trans (owner m).1 (Nat.le_add_right _ _)))).2
  all_goals simp only [Free,Outside,LocalCHash.Apart,LocalCHash.Outside,
    LocalCHash.Separate,LocalCAggregate.Separate] <;> decide

theorem Input.fits (key : Input v m ptr insert bs) (allowed : Available m insert bs) :
    Fits m insert := by
  intro positive miss full
  change (image m (x.slot m)).cap ≤ 4
  change ∀ j, j < (image m (x.slot m)).len → ¬ (data m (address m (x.slot m) j) = data m 24) at miss
  change (image m (x.slot m)).len = (image m (x.slot m)).cap at full
  rw [key.slot] at full ⊢
  rw [key.slot,key.value] at miss
  exact Nat.le_of_not_lt fun large =>
    let ⟨j,bound,same⟩ := allowed positive full large
    miss j bound same

theorem established (key : Input v m ptr insert bs) (table : All v m)
    (allowed : Available m insert bs) :
    Entry v m x ∧ Tail v m x insert ∧ x.slot m = (bucket bs).val ∧ Fits m insert := by
  have b := table _ (index m)
  exact ⟨key.entry b,key.tail b.limit,key.slot,key.fits allowed⟩

run_cmd do
  checkNativeProofAxioms ``Bucket.resident
  checkNativeProofAxioms ``Input.tables
  checkNativeProofAxioms ``Input.entry
  checkNativeProofAxioms ``Input.fits
  checkNativeProofAxioms ``established

end NativeProof.LocalCEntry
