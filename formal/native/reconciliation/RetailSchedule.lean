import RetailWalk
import RetailCoalescing

/-! Read the ordered schedule independently of replay state. An accepted
walk compares each pre-step PC with a displacement in the input and
checks the snapshot at the end of its segment. The pinned layout is
needed at boot only. Successful byte stores preserve all region bases.
The wire equalities mention no intermediate or final machine states. -/
namespace NiuePay.RetailSchedule
open SegmentRetail (Bytes point duration offset)
open RetailRunner (State boot step replay snapshot little walk blocks)
open RetailWalk (Prefix trajectory interval)
open RetailPacket (views)
open RetailRefinement (view Valid)
open RetailBytes (Image Region Request transact perform writeByte)
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

/-- Header offset, then checkpoint offset, both relative to the start
of the history file. The count consumes eight bytes and each PC four. -/
def start (i : Nat) := 4984*i + 4*offset i
def stop (i : Nat) := start i + 8 + 4*duration i

def chunk (h : ByteArray) (p n : Nat) : List Nat :=
  (List.range n).map fun k => 0x100174000 + little h (p+4*k) 4

def segment (h : ByteArray) (i : Nat) := chunk h (start i+8) (duration i)
def stream (h : ByteArray) := (List.range 33).flatMap (segment h)

structure Wire (h : ByteArray) : Prop where
  counts : ∀ i, i < 33 → little h (start i) 8 = duration i
  pcs : stream h = RetailTrace.stream RetailTraceData.pieces

def Layout (s : State) : Prop :=
  s.regions[0]?.map Region.lo = some 0x30ffff000 ∧
  s.regions[1]?.map Region.lo = some 0x330000fa0 ∧
  s.regions[4]?.map Region.lo = some 0x100174000

def Snapshots (h : ByteArray) (fixed : Bytes) : Prop :=
  ∀ i, i < 33 → ∀ s : State, Valid s.toState → Layout s →
    snapshot s h (stop i) = true →
      ContinuousRetail.Snapshot (view s.toState) (point fixed (i+1))

structure Opening (img : ByteArray) (first : State) (fixed : Bytes) : Prop where
  opening : boot img = some first
  input : RetailSeed.Loaded (view first.toState).mem
  entry : view first.toState = point fixed 0
  code : RetailTrace.Loaded RetailTraceData.pages (view first.toState).mem
  layout : RetailCoalescing.layout first = true

variable {s t first : State} {img raw h : ByteArray} {fixed : Bytes} {i j n p : Nat}

theorem boundary (i : Nat) : start (i+1) = stop i + 4976 := by
  unfold stop start
  rw [ContinuousRetail.advance]
  omega

theorem length (h : ByteArray) (i : Nat) :
    ((List.range i).flatMap (segment h)).length = offset i := by
  simp only [List.length_flatMap,segment,chunk,List.length_map,List.length_range,offset]

/-- The schedule cut between segments is on the instruction boundary
even when adjacent segments contain the same PC. -/
theorem cut (h : ByteArray) (hi : i < 33) :
    ((stream h).drop (offset i)).take (duration i) = segment h i := by
  have parts : ∃ rest, stream h =
      (List.range i).flatMap (segment h) ++ (segment h i ++ rest) := by
    have count : 33 = i+1+(33-(i+1)) := by omega
    rw [stream,count,List.range_add,List.range_succ,List.flatMap_append,List.flatMap_append]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
    exact ⟨_,rfl⟩
  obtain ⟨rest,eq⟩ := parts
  have size : duration i = (segment h i).length := by
    simp only [segment,chunk,List.length_map,List.length_range]
  rw [eq,← length h i,size,List.drop_left,List.take_left]

/-- The PC premise may be checked one segment at a time against each
compressed piece. This equation uses only the input bytes. -/
theorem pieces :
    stream h = RetailTrace.stream RetailTraceData.pieces ↔
    ∀ i (hi : i < RetailTraceData.pieces.length),
      segment h i = RetailTrace.emit RetailTraceData.pieces[i] := by
  constructor
  · intro eq k hk
    rw [← cut h (i := k) (by rw [RetailFetch.count.2] at hk;exact hk),eq]
    exact RetailTrace.segment RetailFetch.timing hk
  · intro each
    rw [stream,RetailTrace.stream,List.flatMap_def,List.flatMap_def]
    apply congrArg List.flatten
    apply List.ext_getElem
    · rw [List.length_map,List.length_map,List.length_range,RetailFetch.count.2]
    · intro k _ bound
      rw [List.length_map] at bound
      rw [List.getElem_map,List.getElem_range,List.getElem_map]
      exact each k bound

theorem layout (checked : RetailCoalescing.layout s = true) : Layout s := by
  rw [RetailCoalescing.layout,beq_iff_eq] at checked
  have base (i : Nat) :
      s.regions[i]?.map Region.lo = (RetailBoot.spans[i]?).map Prod.fst := by
    rw [← checked,List.getElem?_map,Array.getElem?_toList,Option.map_map]
    rfl
  exact ⟨base 0,base 1,base 4⟩

variable {before after : Image} {q : Request} {rs : List Request}

theorem stored {a : Nat} {value : UInt8} (ok : writeByte before a value = some after)
    (idx : Nat) : after[idx]?.map Region.lo = before[idx]?.map Region.lo := by
  unfold writeByte at ok
  split at ok <;> try contradiction
  rename_i hr
  dsimp only at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases ok
  rw [Array.getElem?_set]
  split
  · subst idx
    rw [Array.getElem?_eq_getElem hr]
    rfl
  · rfl

theorem accessed (ok : transact before q = some after)
    (idx : Nat) : after[idx]?.map Region.lo = before[idx]?.map Region.lo := by
  unfold transact at ok
  split at ok <;> try contradiction
  split at ok
  · exact stored ok idx
  split at ok <;> try contradiction
  cases ok
  rfl

theorem ordered (ok : rs.foldlM transact before = some after)
    (idx : Nat) : after[idx]?.map Region.lo = before[idx]?.map Region.lo := by
  induction rs generalizing before with
  | nil =>
    have eq : before = after := Option.some.inj ok
    rw [eq]
  | cons r rs ih =>
    change (transact before r).bind (fun m => rs.foldlM transact m) = some after at ok
    cases done : transact before r with
    | none => rw [done] at ok; cases ok
    | some middle =>
      rw [done,Option.bind_some] at ok
      exact (ih ok).trans (accessed done idx)

theorem bases {w : Nat} {e : RetailDecode.Effect}
    (done : RetailBackend.advance s.toState j = some (w,e,t.toState)) (idx : Nat) :
    t.regions[idx]?.map Region.lo = s.regions[idx]?.map Region.lo := by
  unfold RetailBackend.advance at done
  cases hw : RetailBackend.word s.toState with
  | none => simp [hw] at done
  | some word =>
    cases hd : RetailBackend.decode s.toState word with
    | none => simp [hw,hd] at done
    | some z =>
      simp only [hw,hd,Option.bind_eq_bind,Option.bind_some] at done
      split at done <;> try contradiction
      cases hm : perform s.regions z.data with
      | none => rw [hm] at done; cases done
      | some mem =>
        rw [hm] at done
        have eq : mem = t.regions := congrArg (fun v => v.2.2.regions) (Option.some.inj done)
        rw [← eq]
        exact ordered hm idx

theorem preserve (valid : Valid s.toState) (init : Layout s)
    (ok : step raw s j = .ok t) : Valid t.toState ∧ Layout t := by
  obtain ⟨_,_,packet⟩ := RetailPacket.sound ok
  have same := bases (s := s) (t := t) packet.next
  exact ⟨(RetailRefinement.advanceSound valid packet.next).1,
    (same 0).trans init.1,(same 1).trans init.2.1,(same 4).trans init.2.2⟩

theorem reached (init : Opening img first fixed) (pre : Prefix raw first j s)
    (hi : i ≤ j) :
    Valid (trajectory raw first i).toState ∧ Layout (trajectory raw first i) := by
  induction i with
  | zero => exact ⟨(RetailStart.ready init.opening).1,layout init.layout⟩
  | succ i ih =>
    obtain ⟨valid,safe⟩ := ih (by omega)
    exact preserve valid safe (pre.valid i hi)

def pc (raw : ByteArray) (first : State) (j : Nat) := (views (trajectory raw first) j).pc.toNat

theorem location (init : Opening img first fixed) (pre : Prefix raw first j s) :
    pc raw first j = s.pc ∧ s.regions[4]!.lo = 0x100174000 := by
  have good := reached init pre (Nat.le_refl j)
  rw [pre.current] at good
  obtain ⟨obj,found,addr⟩ := Option.map_eq_some_iff.mp good.2.2.2
  obtain ⟨bound,eq⟩ := Array.getElem?_eq_some_iff.mp found
  unfold pc views
  rw [pre.current,getElem!_pos s.regions 4 bound,eq]
  exact ⟨Nat.mod_eq_of_lt good.1.1,addr⟩

/-- In a successful interval each checked displacement is attached to
the pre-state of that exact step. Order and duplicates are preserved. -/
theorem addresses (init : Opening img first fixed) (pre : Prefix raw first j s)
    (ok : walk raw h n j p s = .ok t) :
    (List.range n).map (fun k => pc raw first (j+k)) = chunk h p n := by
  induction n generalizing j p s with
  | zero => rfl
  | succ n ih =>
    rw [walk] at ok
    split at ok <;> try contradiction
    rename_i tested
    have here : s.pc = s.regions[4]!.lo + little h p 4 := by simpa using tested
    obtain ⟨current,base⟩ := location init pre
    cases hs : step raw s j with
    | error reason => rw [hs] at ok; cases ok
    | ok u =>
      rw [hs] at ok
      have tail := ih (RetailWalk.next pre hs) (p := p+4) ok
      unfold chunk at tail ⊢
      rw [List.range_succ_eq_map,List.map_cons,List.map_cons,List.cons.injEq]
      refine ⟨?_,?_⟩
      · simp only [Nat.add_zero,Nat.mul_zero,current,here,base]
      · rw [List.map_map,List.map_map]
        refine Eq.trans ?_ (Eq.trans tail ?_)
        · apply List.map_congr_left
          intro k _
          dsimp only [Function.comp_def]
          rw [show j+k.succ = j+1+k by omega]
        · apply List.map_congr_left
          intro k _
          dsimp only [Function.comp_def]
          rw [show p+4*k.succ = p+4+4*k by omega]

/-- At each segment boundary, all preceding instruction addresses
and closing snapshots correspond to the accepted schedule. -/
structure Checked (raw h : ByteArray) (first : State) (i : Nat) : Prop where
  pcs : (List.range (offset i)).map (pc raw first) = (List.range i).flatMap (segment h)
  saved : ∀ k, k < i →
    snapshot (trajectory raw first (offset (k+1))) h (stop k) = true

theorem append (init : Opening img first fixed) (pre : Prefix raw first (offset i) s)
    (earlier : Checked raw h first i)
    (ok : walk raw h (duration i) (offset i) (start i+8) s = .ok t)
    (saved : snapshot t h (stop i) = true) : Checked raw h first (i+1) := by
  constructor
  · rw [ContinuousRetail.advance,List.range_add,List.map_append,List.map_map,earlier.pcs,
      List.range_succ,List.flatMap_append]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    exact congrArg (List.append _) (addresses init pre ok)
  · intro k hk
    by_cases last : k = i
    · subst k
      rw [ContinuousRetail.advance,(interval pre ok).current]
      exact saved
    · exact earlier.saved k (by omega)

theorem chain (init : Opening img first fixed)
    (counts : ∀ k, k < 33 → little h (start k) 8 = duration k)
    (sum : i+n = 33) (pre : Prefix raw first (offset i) s) (earlier : Checked raw h first i)
    (ok : blocks raw h n (offset i) (start i) s = .ok t) :
    Checked raw h first 33 ∧ start 33 = h.size := by
  induction n generalizing i s with
  | zero =>
    rw [Nat.add_zero] at sum
    rw [blocks] at ok
    split at ok <;> try contradiction
    rename_i done
    simp at done
    rw [← sum]
    exact ⟨earlier,done.2⟩
  | succ n ih =>
    have hi : i < 33 := by omega
    rw [blocks] at ok
    rw [counts _ hi] at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i u entered
    split at ok <;> try contradiction
    rename_i snap
    have next := interval pre entered
    rw [← ContinuousRetail.advance] at next ok
    have inc : start i + 8 + 4*duration i + 4976 = start (i+1) := (boundary i).symm
    rw [inc] at ok
    exact ih (by omega) next (append init pre earlier entered snap) ok

theorem replayed (init : Opening img first fixed)
    (counts : ∀ k, k < 33 → little h (start k) 8 = duration k)
    (ok : replay img raw h = .ok t) :
    Checked raw h first 33 ∧ start 33 = h.size := by
  unfold replay at ok
  rw [init.opening] at ok
  exact chain (i := 0) (n := 33) (s := first) init counts rfl
    ⟨rfl,by rw [ContinuousRetail.offsets.1]; intro i hi; omega⟩
    ⟨rfl,by intro i hi; omega⟩ ok

/-- Every header, displacement and checkpoint byte is inside the input
file. The zero default used by the low-level reader cannot fill a gap. -/
theorem limits (init : Opening img first fixed)
    (counts : ∀ k, k < 33 → little h (start k) 8 = duration k)
    (ok : replay img raw h = .ok t) (hi : i < 33) :
    start i + 8 ≤ stop i ∧
    (∀ k, k < duration i → start i + 8 + 4*k + 4 ≤ stop i) ∧
    stop i + 4976 ≤ h.size := by
  have bound : offset (i+1) ≤ offset 33 := ContinuousRetail.offsets.2.2.2 ⟨i+1,by omega⟩
  rw [← boundary,← (replayed init counts ok).2]
  unfold stop start
  exact ⟨by omega,fun k hk => by omega,by omega⟩

theorem streamEq (init : Opening img first fixed)
    (counts : ∀ k, k < 33 → little h (start k) 8 = duration k)
    (ok : replay img raw h = .ok t) :
    (List.range 20069979).map (fun i => (views (trajectory raw first) i).pc.toNat) =
      stream h := by
  have eq := (replayed init counts ok).1.pcs
  rw [ContinuousRetail.offsets.2.2.1] at eq
  exact eq

theorem schedule (init : Opening img first fixed)
    (counts : ∀ k, k < 33 → little h (start k) 8 = duration k)
    (ok : replay img raw h = .ok t) :
    (List.range 20069979).map (fun i => (views (trajectory raw first) i).pc.toNat) =
      RetailTrace.stream RetailTraceData.pieces ↔
      stream h = RetailTrace.stream RetailTraceData.pieces := by
  rw [streamEq init counts ok]

theorem checkpoints (init : Opening img first fixed)
    (counts : ∀ k, k < 33 → little h (start k) 8 = duration k)
    (checks : Snapshots h fixed) (ok : replay img raw h = .ok t) (hi : i ≤ 33) :
    ContinuousRetail.Snapshot (views (trajectory raw first) (offset i)) (point fixed i) := by
  cases i with
  | zero =>
    rw [ContinuousRetail.offsets.1]
    change ContinuousRetail.Snapshot (view first.toState) _
    rw [init.entry]
    exact ⟨rfl,rfl,rfl,rfl,rfl,fun _ _ => rfl⟩
  | succ k =>
    have bound : offset (k+1) ≤ 20069979 := by
      rw [← ContinuousRetail.offsets.2.2.1]
      exact ContinuousRetail.offsets.2.2.2 ⟨k+1,by omega⟩
    obtain ⟨valid,placed⟩ := reached init (RetailWalk.accepted init.opening ok).1 bound
    exact checks k hi _ valid placed ((replayed init counts ok).1.saved k hi)

theorem evidence (init : Opening img first fixed) (wire : Wire h) (checks : Snapshots h fixed)
    (ok : replay img raw h = .ok t) : RetailWalk.Evidence img raw first fixed :=
  ⟨init.opening,init.input,init.entry,init.code,
    fun _ hi => checkpoints init wire.counts checks ok hi,
    (schedule init wire.counts ok).mpr wire.pcs⟩

#print axioms boundary
#print axioms length
#print axioms cut
#print axioms pieces
#print axioms layout
#print axioms stored
#print axioms accessed
#print axioms ordered
#print axioms bases
#print axioms preserve
#print axioms reached
#print axioms location
#print axioms addresses
#print axioms append
#print axioms chain
#print axioms replayed
#print axioms limits
#print axioms streamEq
#print axioms schedule
#print axioms checkpoints
#print axioms evidence
end NiuePay.RetailSchedule
