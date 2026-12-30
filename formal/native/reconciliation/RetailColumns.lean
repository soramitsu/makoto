import BlockedColumns
import RetailResult

/-! Connect the immutable retail columns to the actual views reached by
SegmentRetail. The descriptor pointers, lengths, input and output registers,
and ledger snapshots are checked against the projected bytes in Lean.
The fixture bytes and their row tests and sums are still external facts.
The machine premises include simulation on hidden state and input bytes
omitted from any separately executed segment. -/
namespace NiuePay.RetailColumns
open Batch (Word Totals Row)
open BlockedColumns
open SegmentReplay (View)
open SegmentRetail (Bytes point raw onStack onResult octet)
open RetailResult (opening result Checked)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Each column ends at its own page boundary, as in retail_link's state::origin. -/
def limit (c : Nat) := 0x202000000 + c * 0x1000000
def bases : Bases := fun c => BitVec.ofNat 64 (limit c - 1000000 * stride c)

theorem layout : ∀ c : Fin 8,
    (bases c).toNat + 1000000 * stride c = limit c ∧
    (bases c).toNat % stride c = 0 ∧
    (bases c).toNat ≥ 0x201000000 + c.val * 0x1000000 ∧
    limit c ≤ 0x209000000 := by decide

def start (k : Nat) := 2*k + 1
def frame (v : View) : Frame :=
  ⟨v.mem, v.sp, fun i => if hi : i < 31 then v.x ⟨i,hi⟩ else 0⟩

abbrev batchSP : Word := 0x30ffff440
abbrev ledger : Word := 0x30ffff4e0

/-- A full little-endian word in a concrete checkpoint's stack image. -/
def matchesWord (idx a : Nat) (v : Word) :=
  ∀ i : Fin 8, octet (raw idx).stack (a+i.val-0x30ffff000) = byte v i.val

instance (idx a : Nat) (v : Word) : Decidable (matchesWord idx a v) := by
  unfold matchesWord
  infer_instance

private theorem word {idx a : Nat} {v : Word}
    (lo : 0x30ffff000 ≤ a) (hi : a+8 ≤ 0x310000000)
    (ok : matchesWord idx a v) (fixed : Bytes) :
    stored (point fixed idx).mem a v := by
  intro i lt
  have eq : (BitVec.ofNat 64 (a+i)).toNat = a+i := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have inside : onStack (BitVec.ofNat 64 (a+i)) := by unfold onStack; omega
  change SegmentRetail.memory fixed (raw idx) _ = _
  rw [SegmentRetail.memory, if_pos inside, eq, ok ⟨i,lt⟩]

/-- All 128 pointer-length pairs, the flags argument on the stack, X1..X7,
the ledger pointer in X0, the link register and both return values. -/
theorem checkpoints : ∀ k : Fin 16,
    let i := start k
    let pre := point (fun _ => none) i
    let post := point (fun _ => none) (i+1)
    pre.sp = batchSP ∧ pre.x 0 = ledger ∧ pre.x 30 = 0x100184aac ∧
    (∀ c : Fin 7, pre.x ⟨c.val+1,by omega⟩ = add batchSP (slot c)) ∧
    matchesWord i batchSP.toNat (add batchSP (slot 7)) ∧
    (∀ c : Fin 8, matchesWord i (batchSP.toNat+slot c) (shift bases (k.val*65535) c) ∧
      matchesWord i (batchSP.toNat+slot c+8) (BitVec.ofNat 64 (width k))) ∧
    post.sp = batchSP ∧ post.x 0 = BitVec.ofNat 64 (width k) ∧ post.x 1 = 0 := by decide

theorem supplied (fixed : Bytes) {k : Nat} (hk : k < 16) :
    Supplied (frame (point fixed (start k))) (shift bases (k*65535)) (width k) := by
  obtain ⟨sp,_,_,regs,flag,entries,_⟩ := checkpoints ⟨k,hk⟩
  have eq : (frame (point fixed (start k))).sp = batchSP := sp
  constructor
  · rw [eq]; decide
  · intro c hc
    rw [eq]
    change (if hi : c+1 < 31 then (point fixed (start k)).x ⟨c+1,hi⟩ else 0) = _
    rw [dif_pos (by omega)]
    exact regs ⟨c,hc⟩
  · rw [eq]
    exact word (by decide) (by decide) flag fixed
  · intro c hc
    rw [eq]
    exact word (by change _ ≤ 0x30ffff440 + 16*(c+1); omega) (by change 0x30ffff440 + 16*(c+1) + 8 ≤ _; omega)
      (entries ⟨c,hc⟩).1 fixed
  · intro c hc
    rw [eq]
    exact word (by change _ ≤ 0x30ffff440 + 16*(c+1) + 8; omega)
      (by change 0x30ffff440 + 16*(c+1) + 8 + 8 ≤ _; omega)
      (entries ⟨c,hc⟩).2 fixed

def address (c j i : Nat) := (bases c).toNat + j * stride c + i

/-- Every column byte has a distinct column region below the stack and output. -/
theorem region {c j i : Nat} (hc : c < 8) (hj : j < 1000000) (hi : i < stride c) :
    0x201000000 + c*0x1000000 ≤ address c j i ∧
    address c j i < limit c ∧ limit c ≤ 0x209000000 ∧
    (BitVec.ofNat 64 (address c j i)).toNat = address c j i := by
  have ⟨endAt,_,lo,upper⟩ := layout ⟨c,hc⟩
  dsimp only at endAt lo upper
  have more := Nat.mul_le_mul_right (stride c) hj
  rw [Nat.succ_mul] at more
  unfold address
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

theorem separate {c d j k i l : Nat} (cd : c < d) (hd : d < 8)
    (hj : j < 1000000) (hk : k < 1000000) (hi : i < stride c) (hl : l < stride d) :
    address c j i < address d k l := by
  have hi := (region (by omega : c < 8) hj hi).2.1
  have lo := (region hd hk hl).1
  unfold limit at hi
  omega

/-- Facts to check against the original memory before running the thunk.
The vector header has eight (capacity, pointer, length) triples. -/
structure Input (mem : Memory) (rs : List Row) : Prop where
  size : rs.length = 1000000
  capture : stored mem 0x320000000 0x320002000
  header : ∀ c, c < 8 →
    stored mem (0x320002000+24*c) 1000000 ∧
    stored mem (0x320002000+24*c+8) (bases c) ∧
    stored mem (0x320002000+24*c+16) 1000000
  columns : ∀ c, c < 8 → ∀ j, j < 1000000 → ∀ i, i < stride c →
    mem (BitVec.ofNat 64 (address c j i)) = some (field (rowAt rs j) c i)

variable {rs : List Row} {fixed : Bytes}

def capture (v : View) (c : Nat) : Option (Word × Word × Word) := do
  let p ← read64 v.mem (v.x 0)
  return (← read64 v.mem (add p (24*c)), ← read64 v.mem (add p (24*c+8)),
          ← read64 v.mem (add p (24*c+16)))

theorem header (img : Input (point fixed 0).mem rs) :
    (point fixed 0).x 0 = 0x320000000 ∧ (point fixed 0).x 8 = 0x330000fa0 ∧
    (point fixed 0).x 30 = 0x340000000 ∧
    ∀ c, c < 8 → capture (point fixed 0) c = some (1000000, bases c, 1000000) := by
  have cap : (point fixed 0).x 0 = 0x320000000 := rfl
  refine ⟨cap,rfl,rfl,?_⟩
  intro c hc
  obtain ⟨sz,ptr,len⟩ := img.header c hc
  have eq : (0x320002000 : Word).toNat = 0x320002000 := rfl
  unfold capture
  rw [cap, storedRead img.capture rfl (by decide)]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [storedRead sz (by rw [addExact (by omega),eq]) (by omega),
      storedRead ptr (by rw [addExact (by omega),eq]; omega) (by omega),
      storedRead len (by rw [addExact (by omega),eq]; omega) (by omega)]
  rfl

theorem backing {mem : Memory} (img : Input mem rs) : Backing mem bases rs := by
  refine ⟨?_, fun c hc => (layout ⟨c,hc⟩).2.1, ?_⟩
  · intro c hc
    rw [img.size,(layout ⟨c,hc⟩).1]
    exact Nat.lt_of_le_of_lt (layout ⟨c,hc⟩).2.2.2 (by decide)
  · intro c hc j hj i hi
    exact img.columns c hc j (by rw [img.size] at hj; exact hj) i hi

/-- A second typed list cannot be substituted for the same initialized input. -/
theorem unique {mem : Memory} {xs : List Row} (img : Input mem rs) (alt : Input mem xs) :
    rs = xs := by
  apply List.ext_getElem (img.size.trans alt.size.symm)
  intro j hj hk
  have eq := (scalar (backing img) hj).symm.trans (scalar (backing alt) hk)
  have rows := congrArg BlockedSource.input (Option.some.inj eq)
  change rowAt rs j = rowAt xs j at rows
  simpa only [rowAt, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hk,
    Option.getD_some] using rows

/-- One byte relation at entry suffices for every reached frame. -/
theorem immutable (img : Input (point fixed 0).mem rs) (idx : Nat) :
    Backing (point fixed idx).mem bases rs := by
  have original := backing img
  refine ⟨original.fits,original.aligned,?_⟩
  intro c hc j hj i hi
  have bound : address c j i < 0x209000000 := by
    have loc := region hc (by rw [img.size] at hj; exact hj : j < 1000000) hi
    exact Nat.lt_of_lt_of_le loc.2.1 loc.2.2.1
  let a := BitVec.ofNat 64 (address c j i)
  have eq : a.toNat = address c j i := by
    unfold a
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have off : ¬onStack a := by unfold onStack; omega
  have out : ¬onResult a := by unfold onResult; omega
  have same : (point fixed idx).mem a = (point fixed 0).mem a := by
    change SegmentRetail.memory fixed _ a = SegmentRetail.memory fixed _ a
    rw [SegmentRetail.memory, if_neg off, if_neg out,
        SegmentRetail.memory, if_neg off, if_neg out]
  exact same.trans (original.bytes c hc j hj i hi)

/-- Stack storage order, with high limbs first. This representation precedes
the caller's permutation into the output buffer. -/
def packed (t : Totals) : List Word :=
  [t.m,t.sh,t.sl,t.ch,t.cl,t.wh,t.wl,t.p,t.qh,t.ql,t.ph,t.pl]

def readLedger (mem : Memory) : Option Totals := do
  let w := fun i => read64 mem (add ledger (8*i))
  return ⟨← w 0, ← w 1, ← w 2, ← w 3, ← w 4, ← w 5,
          ← w 6, ← w 7, ← w 8, ← w 9, ← w 10, ← w 11⟩

private theorem ledgerImage {idx : Nat} {t : Totals}
    (ok : ∀ i : Fin 12, matchesWord idx (ledger.toNat + 8*i.val) ((packed t).getD i.val 0))
    (fixed : Bytes) : readLedger (point fixed idx).mem = some t := by
  have each (i : Nat) (hi : i < 12) : read64 (point fixed idx).mem (add ledger (8*i)) =
      some ((packed t).getD i 0) := by
    have eq : ledger.toNat = 0x30ffff4e0 := rfl
    have data : matchesWord idx (ledger.toNat + 8*i) ((packed t).getD i 0) := ok ⟨i,hi⟩
    exact storedRead (word (by omega) (by omega) data fixed) (addExact (by omega)) (by omega)
  unfold readLedger
  dsimp only
  rw [each 0 (by decide), each 1 (by decide), each 2 (by decide),
      each 3 (by decide), each 4 (by decide), each 5 (by decide),
      each 6 (by decide), each 7 (by decide), each 8 (by decide),
      each 9 (by decide), each 10 (by decide), each 11 (by decide)]
  rfl

def closing : Totals := (BlockedSource.pack ⟨RetailResult.expected,1000000,0⟩).totals

theorem ledgers (fixed : Bytes) {r : BlockedChain.Report} (checked : Checked rs r) :
    readLedger (point fixed 1).mem = some opening ∧
    readLedger (point fixed 32).mem = some r.outcome.totals := by
  have endValue : r.outcome.totals = closing := by
    rw [← BlockedSource.restore r.outcome, BlockedSource.observe, checked.totals]
    rfl
  rw [endValue]
  exact ⟨ledgerImage (by decide) fixed, ledgerImage (by decide) fixed⟩

variable {S : Type} {m : SegmentReplay.Machine S} {s : S}

def enter (k : Nat) := SegmentRetail.offset (start k)
def leave (k : Nat) := enter k + SegmentRetail.duration (start k)

/-- The default is immaterial on every time used below. Boundary proves
that both actual runs return some state at those times. -/
def atStep (m : SegmentReplay.Machine S) (s : S) (n : Nat) : S :=
  (SegmentReplay.run m n s).getD s

def frames (m : SegmentReplay.Machine S) (s : S) (k : Nat) : Frame :=
  frame (m.view (atStep m s (enter k)))

structure Boundary (m : SegmentReplay.Machine S) (s : S) (fixed : Bytes) (k : Nat) : Prop where
  arrived : SegmentReplay.run m (enter k) s = some (atStep m s (enter k))
  returned : SegmentReplay.run m (leave k) s = some (atStep m s (leave k))
  before : m.view (atStep m s (enter k)) = point fixed (start k)
  after : m.view (atStep m s (leave k)) = point fixed (start k + 1)
  argument : (m.view (atStep m s (enter k))).x 0 = ledger
  link : (m.view (atStep m s (enter k))).x 30 = 0x100184aac
  sp : (m.view (atStep m s (leave k))).sp = batchSP
  count : (m.view (atStep m s (leave k))).x 0 = BitVec.ofNat 64 (width k)
  code : (m.view (atStep m s (leave k))).x 1 = 0

theorem reached (allowed : m.allowed s) (entry : m.view s = point fixed 0)
    (evidence : SegmentRetail.Evidence m fixed) {k : Nat} (hk : k < 16) :
    Boundary m s fixed k := by
  obtain ⟨a,b,ra,va,rb,vb⟩ := SegmentRetail.position allowed entry evidence (start k)
    (by unfold start; omega)
  change SegmentReplay.run m (enter k) s = some a at ra
  change SegmentReplay.run m (leave k) s = some b at rb
  have sa : atStep m s (enter k) = a := by rw [atStep,ra]; rfl
  have sb : atStep m s (leave k) = b := by rw [atStep,rb]; rfl
  obtain ⟨_,arg,link,_,_,_,sp,count,code⟩ := checkpoints ⟨k,hk⟩
  constructor
  · rw [sa,ra]
  · rw [sb,rb]
  · rw [sa,va]
  · rw [sb,vb]
  · rw [sa,va]; exact arg
  · rw [sa,va]; exact link
  · rw [sb,vb]; exact sp
  · rw [sb,vb]; exact count
  · rw [sb,vb]; exact code

theorem chain (img : Input (m.view s).mem rs) (entry : m.view s = point fixed 0)
    (visits : ∀ k, k < 16 → Boundary m s fixed k) :
    SuppliedChain (frames m s) bases rs := by
  rw [entry] at img
  refine ⟨img.size,?_,?_⟩
  · intro k hk
    rw [frames,(visits k hk).before]
    exact immutable img (start k)
  · intro k hk
    rw [frames,(visits k hk).before]
    exact supplied fixed hk

/-- Decode both the initial ledger and all 16 sets of arguments from the
reached byte images, then execute the byte-backed driver. -/
def replay (m : SegmentReplay.Machine S) (s : S) : Option BlockedChain.Report :=
  (readLedger (frames m s 0).mem).bind (readDriver (frames m s) 16 0)

/-- Assertions linking the captured input, reached batch boundaries, the
two independent readers and the checked result for this same row list. -/
structure Joined (m : SegmentReplay.Machine S) (s : S) (fixed : Bytes) (rs : List Row) : Prop where
  captures : (m.view s).x 0 = 0x320000000 ∧ (m.view s).x 8 = 0x330000fa0 ∧
    (m.view s).x 30 = 0x340000000 ∧
    ∀ c, c < 8 → capture (m.view s) c = some (1000000,bases c,1000000)
  visits : ∀ k, k < 16 → Boundary m s fixed k
  reads : AllReads (frames m s) bases rs
  initial : readLedger (frames m s 0).mem = some opening
  driver : replay m s = some (result rs)
  source : Checked rs (result rs)
  finalLedger : readLedger (m.view (atStep m s (leave 15))).mem =
    some (result rs).outcome.totals

/-- This is a conditional comparison for a single measured trace. Input
binds the row list to read-only bytes of the actual entry view. Evidence
still has to justify every segment and the hidden-state simulation law. -/
theorem retail (img : Input (m.view s).mem rs)
    (good : ∀ r ∈ rs, r.valid) (sums : RetailResult.aggregate rs = RetailResult.expected)
    (allowed : m.allowed s) (entry : m.view s = point fixed 0)
    (evidence : SegmentRetail.Evidence m fixed) :
    Joined m s fixed rs ∧ (m.view s).pc = 0x100177628 ∧
    ∃ t, SegmentReplay.run m 20069979 s = some t ∧ m.allowed t ∧
      m.view t = point fixed 33 ∧ (m.view t).pc = 0x340000000 ∧
      (m.view t).sp = 0x30ffff5b0 ∧
      (∀ a, onResult a → (m.view t).mem a = some (RetailResult.byteAt
        (BlockedChain.publish (result rs).outcome.totals) (a.toNat-0x330000fa0))) ∧
      ∀ a, ¬onStack a → ¬onResult a → (m.view t).mem a = (m.view s).mem a := by
  obtain ⟨checked,execution⟩ := RetailResult.retail img.size good sums allowed entry evidence
  have visits : ∀ k, k < 16 → Boundary m s fixed k :=
    fun _ hk => reached allowed entry evidence hk
  have suppliedCalls := chain img entry visits
  have ⟨reads,driver,_⟩ := BlockedColumns.million opening suppliedCalls
  have ⟨first,last⟩ := ledgers fixed checked
  have initial : readLedger (frames m s 0).mem = some opening := by
    rw [frames,(visits 0 (by decide)).before]
    exact first
  refine ⟨⟨?_,visits,reads,initial,?_,checked,?_⟩,execution⟩
  · rw [entry] at img ⊢
    exact header img
  · rw [replay,initial,Option.bind_some]
    exact driver
  · rw [(visits 15 (by decide)).after]
    exact last

#print axioms layout
#print axioms checkpoints
#print axioms supplied
#print axioms region
#print axioms separate
#print axioms header
#print axioms backing
#print axioms unique
#print axioms immutable
#print axioms ledgers
#print axioms reached
#print axioms chain
#print axioms retail
end NiuePay.RetailColumns
