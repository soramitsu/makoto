import BlockedChain

/-! Input memory at the grouped batch boundary. The caller supplies a
snapshot for each possible call with initialized immutable columns and
the eight adjusted descriptors. This models the D and Q loads and the
scalar suffix at the level of blocked.h. The instructions that prepare
these descriptors, preserve memory and perform the loads are separate
obligations. The little-endian layout follows DeferredBytes without
importing the generated code for the deferred kernel. -/
namespace NiuePay.BlockedColumns
open Batch BlockedChain
open BlockedSource (raw)
open BlockedRow (Raw)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

abbrev Byte := BitVec 8
abbrev Memory := Word → Option Byte
abbrev Bases := Nat → Word

def add (p : Word) (k : Nat) := p + BitVec.ofNat 64 k
def byte (v : Word) (i : Nat) := v.extractLsb' (8*i) 8

def packD (b : Nat → Byte) : Word :=
  b 7 ++ b 6 ++ b 5 ++ b 4 ++ b 3 ++ b 2 ++ b 1 ++ b 0

def read64 (m : Memory) (p : Word) : Option Word := do
  let b0 ← m (add p 0)
  let b1 ← m (add p 1)
  let b2 ← m (add p 2)
  let b3 ← m (add p 3)
  let b4 ← m (add p 4)
  let b5 ← m (add p 5)
  let b6 ← m (add p 6)
  let b7 ← m (add p 7)
  return b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0

variable {m : Memory} {p : Word} {b : Bases} {rs : List Row}

theorem readD {f : Nat → Byte} (ok : ∀ i, i < 8 → m (add p i) = some (f i)) :
    read64 m p = some (packD f) := by
  unfold read64
  rw [ok 0 (by decide), ok 1 (by decide), ok 2 (by decide), ok 3 (by decide),
      ok 4 (by decide), ok 5 (by decide), ok 6 (by decide), ok 7 (by decide)]
  rfl

theorem littleEndian {x : Word} (ok : ∀ i, i < 8 → m (add p i) = some (byte x i)) :
    read64 m p = some x := by
  rw [readD ok]
  unfold packD byte
  repeat' (rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb'] <;> try rfl)
  exact congrArg some BitVec.extractLsb'_eq_self

theorem unpackD (f : Nat → Byte) (i : Nat) (hi : i < 8) : byte (packD f) i = f i := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro j hj
  simp only [byte, packD, BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and,
    BitVec.getLsbD_append]
  repeat' split
  all_goals
    congr 1
    all_goals first | omega | (congr 1; omega)

theorem addExact {k : Nat} (fits : p.toNat + k < 2^64) :
    (add p k).toNat = p.toNat + k := by
  rw [add, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : k < 2^64), Nat.mod_eq_of_lt fits]

def stride (c : Nat) : Nat := if c = 0 ∨ c = 7 then 1 else 8

def field (r : Row) (c i : Nat) : Byte :=
  match c with
  | 0 => r.k
  | 1 => byte r.s i
  | 2 => byte r.c i
  | 3 => byte r.w i
  | 4 => byte r.n i
  | 5 => byte r.ac i
  | 6 => byte r.af i
  | _ => r.f

def shift (b : Bases) (k : Nat) : Bases := fun c => add (b c) (k * stride c)

def rowAt (xs : List Row) (i : Nat) : Row := xs[i]?.getD ⟨0,0,0,0,0,0,0,0⟩

structure Backing (m : Memory) (b : Bases) (rs : List Row) : Prop where
  fits : ∀ c, c < 8 → (b c).toNat + rs.length * stride c < 2^64
  aligned : ∀ c, c < 8 → (b c).toNat % stride c = 0
  bytes : ∀ c, c < 8 → ∀ j, j < rs.length → ∀ i, i < stride c →
    m (BitVec.ofNat 64 ((b c).toNat + j * stride c + i)) = some (field (rowAt rs j) c i)

theorem adjusted (h : Backing m b rs) {k c : Nat} (hk : k ≤ rs.length) (hc : c < 8) :
    (shift b k c).toNat = (b c).toNat + k * stride c ∧
    (shift b k c).toNat % stride c = 0 := by
  have eq : (shift b k c).toNat = (b c).toNat + k * stride c :=
    addExact (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _) (h.fits c hc))
  exact ⟨eq, by rw [eq,Nat.add_mod,h.aligned c hc,Nat.mul_mod_left,Nat.zero_add,Nat.zero_mod]⟩

theorem drop (h : Backing m b rs) {k : Nat} (hk : k ≤ rs.length) :
    Backing m (shift b k) (rs.drop k) := by
  refine ⟨?_,fun _ hc => (adjusted h hk hc).2,?_⟩
  · intro c hc
    rw [(adjusted h hk hc).1, List.length_drop, Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le hk]
    exact h.fits c hc
  · intro c hc j hj i hi
    rw [List.length_drop] at hj
    rw [(adjusted h hk hc).1, Nat.add_assoc (b c).toNat, ← Nat.add_mul,
        h.bytes c hc (k+j) (by omega) i hi, rowAt, rowAt, List.getElem?_drop]

theorem take (h : Backing m b rs) (k : Nat) : Backing m b (rs.take k) := by
  refine ⟨?_,h.aligned,?_⟩
  · intro c hc
    exact Nat.lt_of_le_of_lt
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by rw [List.length_take]; omega)) _)
      (h.fits c hc)
  · intro c hc j hj i hi
    rw [List.length_take] at hj
    rw [h.bytes c hc j (by omega) i hi, rowAt, rowAt, List.getElem?_take_of_lt (by omega)]

/-- The physical address of every byte is inside its own object, even
at the high lane of the final 128-bit pair. -/
theorem located (h : Backing m b rs) {c j i : Nat}
    (hc : c < 8) (hj : j < rs.length) (hi : i < stride c) :
    (add (shift b j c) i).toNat = (b c).toNat + j * stride c + i ∧
    (add (shift b j c) i).toNat < (b c).toNat + rs.length * stride c ∧
    m (add (shift b j c) i) = some (field (rowAt rs j) c i) := by
  have pos := (adjusted h (Nat.le_of_lt hj) hc).1
  have more := Nat.mul_le_mul_right (stride c) hj
  rw [Nat.succ_mul] at more
  have := h.fits c hc
  have eq := addExact (p := shift b j c) (k := i) (by omega)
  rw [pos] at eq
  refine ⟨eq,by omega,?_⟩
  rw [← h.bytes c hc j hj i hi, ← eq, BitVec.ofNat_toNat, BitVec.setWidth_eq]

def value (r : Row) (c : Nat) : Word :=
  match c with
  | 1 => r.s
  | 2 => r.c
  | 3 => r.w
  | 4 => r.n
  | 5 => r.ac
  | _ => r.af

theorem wordAt (h : Backing m b rs) {j c : Nat}
    (hc : 1 ≤ c ∧ c ≤ 6) (hj : j < rs.length) :
    read64 m (shift b j c) = some (value (rowAt rs j) c) := by
  apply littleEndian
  intro i hi
  have width : stride c = 8 := by rw [stride, if_neg (by omega)]
  rw [(located h (by omega : c < 8) hj (by rwa [width] : i < stride c)).2.2]
  have cases : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem byteAt (h : Backing m b rs) {j c : Nat}
    (hc : c = 0 ∨ c = 7) (hj : j < rs.length) :
    m (shift b j c) = some (field (rowAt rs j) c 0) := by
  have width : stride c = 1 := if_pos hc
  simpa [add] using (located h (by omega : c < 8) hj (by rw [width]; decide : 0 < stride c)).2.2

def readQ (m : Memory) (p : Word) : Option (BitVec 128) := do
  let lo ← read64 m p
  let hi ← read64 m (add p 8)
  return hi ++ lo

def narrow (m : Memory) (b : Bases) (j c i : Nat) :=
  (read64 m (shift b j c)).map (fun v => byte v i)

def wideLane (m : Memory) (b : Bases) (j c i : Nat) :=
  (readQ m (shift b (j + 2*(i/2)) c)).map (fun v => v.extractLsb' (64*(i%2)) 64)

private theorem shiftAdd (k j c : Nat) :
    add (shift b k c) (j * stride c) = shift b (k+j) c := by
  simp only [shift, add, Nat.add_mul, BitVec.ofNat_add, BitVec.add_assoc]

theorem byteLane (h : Backing m b rs) {j c i : Nat}
    (hc : c = 0 ∨ c = 7) (hj : j+8 ≤ rs.length) (hi : i < 8) :
    narrow m b j c i = some (field (rowAt rs (j+i)) c 0) := by
  let f := fun a => field (rowAt rs (j+a)) c 0
  have width : stride c = 1 := if_pos hc
  have ok (a : Nat) (ha : a < 8) : m (add (shift b j c) a) = some (f a) := by
    have eq := shiftAdd (b := b) j a c
    rw [width, Nat.mul_one] at eq
    rw [eq, byteAt h hc (by omega)]
  rw [narrow, readD ok, Option.map_some, unpackD _ _ hi]

theorem pairLane (h : Backing m b rs) {j c i : Nat}
    (hc : 1 ≤ c ∧ c ≤ 6) (hj : j+8 ≤ rs.length) (hi : i < 8) :
    wideLane m b j c i = some (value (rowAt rs (j+i)) c) := by
  let a := j + 2*(i/2)
  have fits : a+1 < rs.length := by unfold a; omega
  have eq := shiftAdd (b := b) a 1 c
  rw [Nat.one_mul, show stride c = 8 from if_neg (by omega)] at eq
  have q : readQ m (shift b a c) =
      some (value (rowAt rs (a+1)) c ++ value (rowAt rs a) c) := by
    rw [readQ, eq, wordAt h hc (by omega), wordAt h hc fits]
    rfl
  rw [wideLane,q,Option.map_some]
  have cases : i%2 = 0 ∨ i%2 = 1 := by omega
  rcases cases with even | odd
  · rw [even, show j+i = a by unfold a; omega]
    exact congrArg some BitVec.extractLsb'_append_eq_right
  · rw [odd, show j+i = a+1 by unfold a; omega]
    exact congrArg some BitVec.extractLsb'_append_eq_left

def loadLane (m : Memory) (b : Bases) (j i : Nat) : Option Raw := do
  let w := fun c => wideLane m b j c i
  return ⟨← narrow m b j 0 i, ← w 1, ← w 2, ← w 3, ← w 4, ← w 5, ← w 6,
    ← narrow m b j 7 i⟩

theorem vector (h : Backing m b rs) {j i : Nat} (hj : j+8 ≤ rs.length) (hi : i < 8) :
    loadLane m b j i = some (raw (rowAt rs (j+i))) := by
  unfold loadLane
  dsimp only
  rw [byteLane h (by decide) hj hi, byteLane h (by decide) hj hi,
      pairLane h (by decide) hj hi, pairLane h (by decide) hj hi,
      pairLane h (by decide) hj hi, pairLane h (by decide) hj hi,
      pairLane h (by decide) hj hi, pairLane h (by decide) hj hi]
  rfl

def loadRow (m : Memory) (b : Bases) (j : Nat) : Option Raw := do
  let p := shift b j
  return ⟨← m (p 0), ← read64 m (p 1), ← read64 m (p 2), ← read64 m (p 3),
    ← read64 m (p 4), ← read64 m (p 5), ← read64 m (p 6), ← m (p 7)⟩

theorem scalar (h : Backing m b rs) {j : Nat} (hj : j < rs.length) :
    loadRow m b j = some (raw (rowAt rs j)) := by
  unfold loadRow
  dsimp only
  rw [byteAt h (by decide) hj, byteAt h (by decide) hj, wordAt h (by decide) hj,
      wordAt h (by decide) hj, wordAt h (by decide) hj, wordAt h (by decide) hj,
      wordAt h (by decide) hj, wordAt h (by decide) hj]
  rfl

private theorem sliceAt {w n i : Nat} (hi : i < n) (xs : List Row) :
    (slices w n xs)[i]? = some ((xs.drop (i*w)).take w) := by
  induction n generalizing i xs with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [slices]
    | succ i =>
      rw [slices, List.getElem?_cons_succ, ih (by omega), List.drop_drop,
          Nat.succ_mul, Nat.add_comm w]

/-- A group load is tied to the actual nested list used by the arithmetic
proof. Both narrow columns use one D load. The other six use four
consecutive Q loads with pair number i/2 and word number i%2. -/
theorem groupLoad (h : Backing m b rs) {g j : Nat}
    (hg : g < rs.length/256) (hj : j < 32) (i : Fin 8) :
    ∃ block octet, (groups rs)[g]? = some block ∧ block[j]? = some octet ∧
      loadLane m b (g*256+j*8) i.val = some (octet i) := by
  let xs := (rs.drop (g*256)).take 256
  refine ⟨group xs, lanes ((xs.drop (j*8)).take 8),?_,?_,?_⟩
  · rw [groups, List.getElem?_map, sliceAt hg]; rfl
  · rw [group, List.getElem?_map, sliceAt hj]; rfl
  · rw [vector h (by omega) i.isLt]
    unfold lanes rowAt xs
    rw [List.getElem?_take_of_lt i.isLt, List.getElem?_drop,
        List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_assoc]

/-- A rejected group rolls back to its first row. Any number of groups
can have committed before scalar replay, including zero. -/
theorem suffix (h : Backing m b rs) {k : Nat} (hk : k ≤ rs.length) :
    Backing m (shift b k) (rs.drop k) ∧
    ∀ j, j < rs.length-k →
      (rs.map raw)[k+j]? = loadRow m (shift b k) j := by
  refine ⟨drop h hk, ?_⟩
  intro j hj
  rw [scalar (drop h hk) (by rwa [List.length_drop]), rowAt, List.getElem?_drop,
      List.getElem?_map, List.getElem?_eq_getElem (by omega)]
  rfl

theorem tailLoad (h : Backing m b rs) {j : Nat} (hj : j < rs.length%256) :
    (tail rs)[j]? = loadRow m (shift b (rs.length/256*256)) j := by
  rw [tail, List.getElem?_map, List.getElem?_drop,
      ← (suffix h (Nat.div_mul_le_self rs.length 256)).2 j (by omega), List.getElem?_map]

structure Frame where
  mem : Memory
  sp : Word
  x : Nat → Word

def slot (c : Nat) := 16*(c+1)
def stored (m : Memory) (a : Nat) (v : Word) :=
  ∀ i, i < 8 → m (BitVec.ofNat 64 (a+i)) = some (byte v i)

theorem storedRead {a : Nat} {v : Word} (h : stored m a v)
    (eq : p.toNat = a) (fits : a+8 ≤ 2^64) : read64 m p = some v := by
  apply littleEndian
  intro i hi
  have pos : (add p i).toNat = a+i := by rw [addExact (by omega),eq]
  rw [← h i hi, ← pos, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- Incoming Darwin ARM64 argument locations. The caller builds a 160-byte
frame. X1..X7 are pointers and the flags pointer is the word at SP. -/
structure Supplied (f : Frame) (data : Bases) (n : Nat) : Prop where
  stack : f.sp.toNat + 160 ≤ 2^64 ∧ f.sp.toNat % 16 = 0
  regs : ∀ c, c < 7 → f.x (c+1) = add f.sp (slot c)
  flags : stored f.mem f.sp.toNat (add f.sp (slot 7))
  pointers : ∀ c, c < 8 → stored f.mem (f.sp.toNat+slot c) (data c)
  counts : ∀ c, c < 8 → stored f.mem (f.sp.toNat+slot c+8) (BitVec.ofNat 64 n)

def argument (f : Frame) (c : Nat) :=
  if c < 7 then some (f.x (c+1)) else read64 f.mem f.sp

def descriptor (f : Frame) (c : Nat) : Option (Word × Word) := do
  let p ← argument f c
  return (← read64 f.mem p, ← read64 f.mem (add p 8))

theorem decoded {f : Frame} {n : Nat} (h : Supplied f b n) {c : Nat} (hc : c < 8) :
    descriptor f c = some (b c, BitVec.ofNat 64 n) := by
  have bound := h.stack.1
  have off : slot c ≤ 128 := by unfold slot; omega
  have arg : (if c < 7 then some (f.x (c+1)) else read64 f.mem f.sp) =
      some (add f.sp (slot c)) := by
    split
    · rw [h.regs c (by assumption)]
    · rw [show c = 7 by omega]
      exact storedRead h.flags rfl (by omega)
  have eq := addExact (p := f.sp) (k := slot c) (by omega)
  have len : (add (add f.sp (slot c)) 8).toNat = f.sp.toNat + slot c + 8 := by
    rw [addExact (by omega),eq]
  unfold descriptor argument
  rw [arg]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [storedRead (h.pointers c hc) eq (by omega), storedRead (h.counts c hc) len (by omega)]
  rfl

def width (callIndex : Nat) := if callIndex = 15 then 16975 else 65535

structure SuppliedChain (frames : Nat → Frame) (b : Bases) (rs : List Row) : Prop where
  size : rs.length = 1000000
  bytes : ∀ k, k < 16 → Backing (frames k).mem b rs
  entry : ∀ k, k < 16 → Supplied (frames k) (shift b (k*65535)) (width k)

structure Reads (f : Frame) (b : Bases) (xs : List Row) : Prop where
  columns : Backing f.mem b xs
  descriptors : ∀ c, c < 8 → descriptor f c = some (b c, (shape xs).kind)
  valid : (shape xs).valid ∧ (shape xs).kind.toNat = xs.length
  vectors : ∀ g, g < xs.length/256 → ∀ j, j < 32 → ∀ i : Fin 8,
    ∃ block octet, (groups xs)[g]? = some block ∧ block[j]? = some octet ∧
      loadLane f.mem b (g*256+j*8) i.val = some (octet i)
  remainder : ∀ j, j < xs.length%256 →
    (tail xs)[j]? = loadRow f.mem (shift b (xs.length/256*256)) j
  replay : ∀ k, k ≤ xs.length →
    ((shape xs).kind - BitVec.ofNat 64 k).toNat = xs.length-k ∧
    Backing f.mem (shift b k) (xs.drop k) ∧
    ∀ j, j < xs.length-k → (xs.map raw)[k+j]? = loadRow f.mem (shift b k) j

theorem batch {f : Frame} (bytes : Backing f.mem b rs) (entry : Supplied f b rs.length)
    (bound : rs.length ≤ 65535) : Reads f b rs := by
  have size : (shape rs).kind.toNat = rs.length := by
    change (BitVec.ofNat 64 rs.length).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨bytes,fun _ hc => decoded entry hc,
    ⟨⟨by omega,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,size⟩,
    fun _ hg _ hj => groupLoad bytes hg hj, fun _ hj => tailLoad bytes hj,?_⟩
  intro k hk
  refine ⟨?_, suffix bytes hk⟩
  have count : (BitVec.ofNat 64 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), size, count]

variable {frames : Nat → Frame}

def AllReads (frames : Nat → Frame) (b : Bases) (rs : List Row) :=
  ∀ before block after, partition rs = before ++ block :: after →
    Reads (frames before.length) (shift b (before.length*65535)) block

theorem allReads (h : SuppliedChain frames b rs) : AllReads frames b rs := by
  intro before block after splitAt
  obtain ⟨small,front,len⟩ := position h.size splitAt
  have entry := h.entry before.length (by omega)
  have bytes := h.bytes before.length (by omega)
  have flat := (layout h.size).1
  rw [splitAt, List.flatten_append, List.flatten_cons] at flat
  have inside : before.flatten.length ≤ rs.length := by rw [← flat,List.length_append]; omega
  have view := take (drop bytes inside) block.length
  have selected : (rs.drop before.flatten.length).take block.length = block := by
    rw [← flat, List.drop_left, List.take_left]
  rw [selected,front] at view
  apply batch view
  · rw [len]
    exact entry
  · rw [len]; split <;> decide

/-- Require all eight arguments, or all eight lanes, to be readable. -/
def eight {α : Type} (f : Nat → Option α) : Option (Fin 8 → α) :=
  if ok : (List.finRange 8).all (fun i => (f i.val).isSome) = true then
    some (fun i => (f i.val).get (List.all_eq_true.mp ok i (List.mem_finRange i)))
  else none

private theorem eightExact {α : Type} {f : Nat → Option α} {xs : Fin 8 → α}
    (ok : ∀ i : Fin 8, f i.val = some (xs i)) : eight f = some xs := by
  have check : (List.finRange 8).all (fun i => (f i.val).isSome) = true := by
    apply List.all_eq_true.mpr
    intro i _
    rw [ok i]
    rfl
  rw [eight, dif_pos check]
  exact congrArg some (funext (fun i => Option.get_of_eq_some _ (ok i)))

def gather {α : Type} (n : Nat) (f : Nat → Option α) := (List.range n).mapM f

private theorem gatherExact {α : Type} {f : Nat → Option α} {xs : List α} {n : Nat}
    (size : n = xs.length) (ok : ∀ i, i < n → f i = xs[i]?) :
    gather n f = some xs := by
  have part (k : Nat) (hk : k ≤ n) : (List.range k).mapM f = some (xs.take k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have lt : k < xs.length := by omega
      rw [List.range_succ, List.mapM_append, ih (by omega), List.mapM_cons, ok k (by omega),
          List.getElem?_eq_getElem lt, List.take_succ_eq_append_getElem lt]
      rfl
  simpa only [gather, List.take_of_length_le (Nat.le_of_eq size.symm)] using part n (Nat.le_refl n)

def readGroup (m : Memory) (b : Bases) (g : Nat) :=
  gather 32 (fun j => eight (loadLane m b (g*256+j*8)))

theorem readGroups (h : Backing m b rs) :
    gather (rs.length/256) (readGroup m b) = some (groups rs) := by
  obtain ⟨count,octets,_⟩ := geometry rs
  apply gatherExact count.symm
  intro g hg
  have hg' : g < (groups rs).length := by omega
  rw [List.getElem?_eq_getElem hg']
  have len := octets _ (List.getElem_mem hg')
  apply gatherExact len.symm
  intro j hj
  have hj' : j < (groups rs)[g].length := by omega
  rw [List.getElem?_eq_getElem hj']
  apply eightExact
  intro i
  obtain ⟨block,octet,gb,jo,load⟩ := groupLoad h hg hj i
  rw [List.getElem?_eq_getElem hg'] at gb
  cases Option.some.inj gb
  rw [List.getElem?_eq_getElem hj'] at jo
  cases Option.some.inj jo
  exact load

theorem readTail (h : Backing m b rs) :
    gather (rs.length%256) (loadRow m (shift b (rs.length/256*256))) = some (tail rs) :=
  gatherExact (geometry rs).2.2.symm (fun _ hj => (tailLoad h hj).symm)

abbrev Descriptors := Fin 8 → Word × Word

def lengths (d : Descriptors) : Lengths :=
  ⟨(d 0).2,(d 1).2,(d 2).2,(d 3).2,(d 4).2,(d 5).2,(d 6).2,(d 7).2⟩

def pointers (d : Descriptors) : Bases := fun c => (d (Fin.ofNat 8 c)).1

def readSlice (m : Memory) (b : Bases) (n : Lengths) (s : Totals) :
    Option (Outcome Totals × Nat) := do
  let size := n.kind.toNat
  if n.valid then
    let gs ← gather (size/256) (readGroup m b)
    let ts ← gather (size%256) (loadRow m (shift b (size/256*256)))
    return (BlockedSource.pack (BlockedSource.execute n s ts gs),size)
  else return (⟨s,0,7⟩,size)

def readCall (f : Frame) (s : Totals) :=
  (eight (descriptor f)).bind fun d => readSlice f.mem (pointers d) (lengths d) s

private theorem restricted {d : Bases} (h : Backing m b rs) (eq : ∀ c, c < 8 → d c = b c) :
    Backing m d rs := by
  refine ⟨?_,?_,?_⟩
  · intro c hc; rw [eq c hc]; exact h.fits c hc
  · intro c hc; rw [eq c hc]; exact h.aligned c hc
  · intro c hc; rw [eq c hc]; exact h.bytes c hc

theorem readCallExact {f : Frame} (h : Reads f b rs) (s : Totals) :
    readCall f s = some (call s rs, rs.length) := by
  let d : Descriptors := fun c => (b c.val, (shape rs).kind)
  have table : eight (descriptor f) = some d :=
    eightExact (fun i => h.descriptors i.val i.isLt)
  have data : Backing f.mem (pointers d) rs := by
    apply restricted h.columns
    intro c hc
    change b (c%8) = b c
    rw [Nat.mod_eq_of_lt hc]
  have n : lengths d = shape rs := rfl
  rw [readCall,table,Option.bind_some,n]
  unfold readSlice
  dsimp only
  rw [if_pos h.valid.1, h.valid.2, readGroups data, readTail data]
  rfl

/-- Read the call only when reached. The grouped inputs of a reached
call are projected eagerly from its immutable snapshot. This specifies
values without prescribing the physical order of individual loads. -/
def readDriver (frames : Nat → Frame) : Nat → Nat → Totals → Option Report
  | 0, _, s => some ⟨⟨s,0,0⟩,0,none,some (publish s)⟩
  | fuel+1, k, s => (readCall (frames k) s).bind fun p =>
      if good p.1 p.2 then (readDriver frames fuel (k+1) p.1.totals).map (advance p.1)
      else some (stop p.1 p.2)

theorem readDriverExact (reads : AllReads frames b rs) (s : Totals)
    {before rest : List (List Row)} (splitAt : partition rs = before ++ rest) :
    readDriver frames rest.length before.length s = some (drive s rest) := by
  induction rest generalizing before s with
  | nil => rfl
  | cons xs more ih =>
    have next : partition rs = (before ++ [xs]) ++ more := by
      rw [splitAt,List.append_assoc,List.singleton_append]
    have rest := ih (call s xs).totals next
    rw [List.length_append,List.length_singleton] at rest
    rw [List.length_cons,readDriver,readCallExact (reads before xs more splitAt),
        Option.bind_some,drive]
    dsimp only
    split
    · rw [rest]; rfl
    · rfl

/-- Run the byte-backed driver from the first call. There is no typed
row list, assumed success or preselected refusal in its inputs. -/
theorem million (s : Totals) (h : SuppliedChain frames b rs) :
    AllReads frames b rs ∧
    readDriver frames 16 0 s = some (drive s (partition rs)) ∧
    Million s rs (drive s (partition rs)) := by
  have reads := allReads h
  have eq := readDriverExact reads s (before := []) (rest := partition rs) rfl
  rw [(layout h.size).2.2, List.length_nil] at eq
  exact ⟨reads,eq,BlockedChain.million s h.size⟩

#print axioms readD
#print axioms littleEndian
#print axioms unpackD
#print axioms addExact
#print axioms adjusted
#print axioms drop
#print axioms take
#print axioms located
#print axioms wordAt
#print axioms byteAt
#print axioms byteLane
#print axioms pairLane
#print axioms vector
#print axioms scalar
#print axioms groupLoad
#print axioms suffix
#print axioms tailLoad
#print axioms storedRead
#print axioms decoded
#print axioms batch
#print axioms allReads
#print axioms readGroups
#print axioms readTail
#print axioms readCallExact
#print axioms readDriverExact
#print axioms million
end NiuePay.BlockedColumns
