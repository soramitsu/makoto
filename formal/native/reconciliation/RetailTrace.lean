import SeededSupport

/-! A compressed list of pre-step instruction addresses. Concatenation
keeps both sides in order. A repeat reuses an entire piece. The low bit
of a choice word selects the first irregular scalar iteration. Program
checks operate on the short representation and prove facts about the full
list without asking the kernel to expand twenty million elements. -/
namespace NiuePay.RetailTrace
open SegmentReplay (Machine View)
open SegmentRetail (Bytes)
open HiddenRegisters (sites)
open SeededSupport (Image PCs)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

inductive Piece where
  | span (first count : Nat)
  | pair (a b : Piece)
  | times (count : Nat) (a : Piece)
  | choices (count bits : Nat) (a b : Piece)

def consecutive (first count : Nat) :=
  (List.range count).map (fun i => first + 4*i)

def select {α : Type} (count bits : Nat) (a b : α) :=
  (List.range count).map (fun i => if bits.testBit i then b else a)

def emit : Piece → List Nat
  | .span first count => consecutive first count
  | .pair a b => emit a ++ emit b
  | .times n a => (List.replicate n (emit a)).flatten
  | .choices n bits a b => (select n bits (emit a) (emit b)).flatten

def cost : Piece → Nat
  | .span _ count => count
  | .pair a b => cost a + cost b
  | .times n a => n * cost a
  | .choices n bits a b => (select n bits (cost a) (cost b)).sum

theorem length (p : Piece) : (emit p).length = cost p := by
  induction p with
  | span => simp [emit,cost,consecutive]
  | pair _ _ a b => rw [emit,List.length_append,a,b,cost]
  | times _ _ a =>
    rw [emit,List.length_flatten,List.map_replicate,List.sum_replicate_nat,a,cost]
  | choices _ _ _ _ a b =>
    simp only [emit,cost,List.length_flatten,select,List.map_map,Function.comp_def,apply_ite
      List.length,a,b]

abbrev Ranges := List (Nat × Nat)

def addresses (rs : Ranges) := rs.flatMap (fun x => consecutive x.1 x.2)

def inside (p n : Nat) (r : Nat × Nat) : Bool :=
  decide (r.1 ≤ p ∧ (p-r.1) % 4 = 0 ∧ p+4*n ≤ r.1+4*r.2)

def safe (rs : Ranges) : Piece → Bool
  | .span p n => rs.any (inside p n)
  | .pair a b => safe rs a && safe rs b
  | .times n a => decide (0 < n) && safe rs a
  | .choices n bits a b => decide (0 < n ∧ bits < 2^n) && (safe rs a && safe rs b)

private theorem span {rs : Ranges} {p n x : Nat} (ok : rs.any (inside p n) = true)
    (hit : x ∈ consecutive p n) : x ∈ addresses rs := by
  obtain ⟨⟨base,count⟩,found,check⟩ := List.any_eq_true.mp ok
  have ⟨lo,aligned,hi⟩ : base ≤ p ∧ (p-base) % 4 = 0 ∧ p+4*n ≤ base+4*count :=
    of_decide_eq_true check
  obtain ⟨i,small,rfl⟩ := List.mem_map.mp hit
  have bound := List.mem_range.mp small
  apply List.mem_flatMap_of_mem found
  exact List.mem_map.mpr ⟨(p-base)/4+i,List.mem_range.mpr (by omega),
    by show base + 4*((p-base)/4+i) = p+4*i; omega⟩

theorem covered {rs : Ranges} {p : Piece} (ok : safe rs p = true)
    {x : Nat} (hit : x ∈ emit p) : x ∈ addresses rs := by
  induction p with
  | span => exact span ok hit
  | pair _ _ a b =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ok
    rcases List.mem_append.mp hit with left | right
    · exact a ha left
    · exact b hb right
  | times _ _ a =>
    obtain ⟨ys,part,whereIn⟩ := List.mem_flatten.mp hit
    rw [List.eq_of_mem_replicate part] at whereIn
    exact a (Bool.and_eq_true_iff.mp ok).2 whereIn
  | choices _ _ _ _ a b =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2
    obtain ⟨ys,part,whereIn⟩ := List.mem_flatten.mp hit
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp part
    split at whereIn
    · exact b hb whereIn
    · exact a ha whereIn

def stream (ps : List Piece) := ps.flatMap emit

theorem durations (ps : List Piece) : ps.map (fun p => (emit p).length) = ps.map cost := by
  simp only [length]

theorem total (ps : List Piece) : (stream ps).length = (ps.map cost).sum := by
  rw [stream,List.length_flatMap,durations]

theorem offsets {ps : List Piece} (times : ps.map cost = SegmentRetailData.costs)
    (i : Nat) (bound : i ≤ 33) :
    (stream (ps.take i)).length = SegmentRetail.offset i := by
  have size : SegmentRetailData.costs.length = 33 := by decide
  rw [total,List.map_take,times,SegmentRetail.offset]
  apply congrArg List.sum
  apply List.ext_getElem
  · rw [List.length_take,List.length_map,List.length_range,size,Nat.min_eq_left bound]
  · intro j hj hk
    rw [List.length_map,List.length_range] at hk
    rw [List.getElem_take,List.getElem_map,List.getElem_range,SegmentRetail.duration,
      List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by omega)]
    rfl

/-- The segment lengths locate the complete ordered expansion at every
cut. No instruction can be dropped at the junction of two pieces. -/
theorem segment {ps : List Piece} (times : ps.map cost = SegmentRetailData.costs)
    {i : Nat} (hi : i < ps.length) :
    ((stream ps).drop (SegmentRetail.offset i)).take (SegmentRetail.duration i) = emit ps[i] := by
  have size : SegmentRetailData.costs.length = 33 := by decide
  have len := congrArg List.length times
  rw [List.length_map] at len
  have count : SegmentRetail.duration i = (emit ps[i]).length := by
    rw [SegmentRetail.duration,← times,List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [List.length_map]; exact hi),List.getElem_map,length]
    rfl
  have parts : stream ps = stream (ps.take i) ++ (emit ps[i] ++ stream (ps.drop (i+1))) := by
    have same := congrArg stream (List.take_append_drop i ps).symm
    simp only [stream,List.flatMap_append,List.drop_eq_getElem_cons hi,List.flatMap_cons] at same
    exact same
  rw [parts,← offsets times i (by omega),count,List.drop_left,List.take_left]

theorem listed {rs : Ranges} {ps : List Piece} (inventory : addresses rs = sites.map Prod.fst)
    (safeAll : ps.all (safe rs) = true) {x : Nat} (hit : x ∈ stream ps) :
    x ∈ sites.map Prod.fst := by
  obtain ⟨p,which,inside⟩ := List.mem_flatMap.mp hit
  rw [← inventory]
  exact covered (List.all_eq_true.mp safeAll p which) inside

/-- The runtime observation only identifies the ordered PC stream,
including duplicates. There are no instruction words in this premise. -/
def Recorded {S : Type} (m : Machine S) (states : Nat → S) (ps : List Piece) : Prop :=
  (List.range 20069979).map (fun i => (m.view (states i)).pc.toNat) = stream ps

theorem pcs {S : Type} {m : Machine S} {states : Nat → S} {ps : List Piece} {rs : Ranges}
    (inventory : addresses rs = sites.map Prod.fst) (safeAll : ps.all (safe rs) = true)
    (recorded : Recorded m states ps) : PCs m states := by
  intro i hi
  apply listed inventory safeAll
  rw [← recorded]
  exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩

/-- Absolute 4 KiB page number to the little-endian natural number
formed by all 4,096 bytes of the linked page. -/
abbrev Pages := Nat → Option Nat

def Loaded (pages : Pages) (mem : Bytes) : Prop :=
  ∀ p w, pages p = some w → ∀ i, i < 4096 →
    mem (BitVec.ofNat 64 (4096*p+i)) = some (BitVec.ofNat 8 (w >>> (8*i)))

def present (pages : Pages) (addr : Nat) := (pages (addr / 4096)).isSome
def shifted (pages : Pages) (addr : Nat) := (pages (addr / 4096)).getD 0 >>> (8*(addr%4096))
def byte (pages : Pages) (addr : Nat) := shifted pages addr % 256
def word (pages : Pages) (pc : Nat) :=
  byte pages pc + 256 * byte pages (pc+1) + 65536 * byte pages (pc+2) +
  16777216 * byte pages (pc+3)

def matchesSite (pages : Pages) (s : Nat × Nat) : Bool :=
  present pages s.1 && present pages (s.1+1) && present pages (s.1+2) &&
  present pages (s.1+3) && decide (word pages s.1 = s.2)

private theorem one {pages : Pages} {mem : Bytes} (loaded : Loaded pages mem)
    (addr : Nat) (hit : present pages addr = true) :
    mem (BitVec.ofNat 64 addr) = some (BitVec.ofNat 8 (shifted pages addr)) := by
  cases eq : pages (addr / 4096) with
  | none => simp only [present,eq,Option.isSome_none] at hit; cases hit
  | some w =>
    have data := loaded _ w eq _ (Nat.mod_lt addr (show 0 < 4096 by decide))
    rw [Nat.div_add_mod] at data
    rw [shifted,eq]
    exact data

theorem image {pages : Pages} {entry : View} (ok : sites.all (matchesSite pages) = true)
    (loaded : Loaded pages entry.mem) : Image entry := by
  intro p w site
  have checked := List.all_eq_true.mp ok _ site
  simp only [matchesSite,Bool.and_eq_true,decide_eq_true_eq] at checked
  obtain ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,value⟩ := checked
  have next (n : Nat) : BitVec.ofNat 64 p + BitVec.ofNat 64 n =
      BitVec.ofNat 64 (p+n) := BitVec.ofNat_add_ofNat p n
  simp only [HiddenSupport.fetch]
  rw [show BitVec.ofNat 64 p + 1 = BitVec.ofNat 64 (p+1) from next 1,
      show BitVec.ofNat 64 p + 2 = BitVec.ofNat 64 (p+2) from next 2,
      show BitVec.ofNat 64 p + 3 = BitVec.ofNat 64 (p+3) from next 3,
      one loaded _ a,one loaded _ b,one loaded _ c,one loaded _ d]
  exact congrArg some value

#print axioms length
#print axioms covered
#print axioms durations
#print axioms total
#print axioms offsets
#print axioms segment
#print axioms listed
#print axioms pcs
#print axioms image
end NiuePay.RetailTrace
