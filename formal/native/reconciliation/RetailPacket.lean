import RetailRunner
import RetailRefinement

/-! Invert successful record checks in the executable Lean interpreter.
The delta checker validates exactly the ordered 97-slot difference
list derived from the instruction, including both halves of each vector.
No packet bytes may substitute for a machine update. -/
namespace NiuePay.RetailPacket
open RetailDecode (Registers Effect updated)
open RetailDelta (changes unpacked)
open RetailRunner (State step little octet registers dataMatches)
open RetailBackend (advance values)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private def entries (after : Registers) (b : ByteArray) (start : Nat) (ks : List Nat) :
    Bool := Id.run do
  let mut p := start
  for k in ks do
    if k ≥ 97 || octet b p != k || little b (p+1) 8 != unpacked after k then
      return false
    p := p+9
  return true

def Value (after : Registers) (b : ByteArray) (pos k : Nat) : Prop :=
  k < 97 ∧ octet b pos = k ∧ little b (pos+1) 8 = unpacked after k

variable {r : Registers} {b : ByteArray} {pos count idx : Nat} {e : Effect}

private theorem head (r : Registers) (b : ByteArray) (pos k : Nat) (ks : List Nat) :
    entries r b pos (k::ks) = true ↔ Value r b pos k ∧ entries r b (pos+9) ks = true := by
  simp only [entries,List.forIn_cons,pure_bind]
  cases h : (decide (k ≥ 97) || octet b pos != k || little b (pos+1) 8 != unpacked r k) with
  | true =>
    have invalid : ¬Value r b pos k := by
      rintro ⟨lo,eq,val⟩
      simp [Nat.not_le_of_gt lo,eq,val] at h
    rw [if_pos rfl]
    exact ⟨fun bad => (by cases bad), fun h => False.elim (invalid h.1)⟩
  | false =>
    have valid : Value r b pos k := by
      simp at h
      exact ⟨h.1.1,h.1.2,h.2⟩
    rw [if_neg (by decide : ¬false = true),and_iff_right valid]
    rfl

private theorem sequence (r : Registers) (b : ByteArray) (pos : Nat) (ks : List Nat) :
    entries r b pos ks = true ↔
      ∀ i k, ks[i]? = some k → Value r b (pos + 9*i) k := by
  induction ks generalizing pos with
  | nil => simp [entries]
  | cons k ks ih =>
    rw [head,ih]
    constructor
    · rintro ⟨first,tail⟩ i j hit
      cases i with
      | zero => cases hit; exact first
      | succ i =>
        rw [show pos + 9*(i+1) = pos+9+9*i by omega]
        exact tail i j (by simpa using hit)
    · intro all
      refine ⟨all 0 k rfl,?_⟩
      intro i j hit
      rw [show pos+9+9*i = pos + 9*(i+1) by omega]
      exact all (i+1) j (by simpa using hit)

theorem delta : registers r e b pos count = true ↔ count = (changes r e).length ∧
    ∀ i k, (changes r e)[i]? = some k → Value (updated e.writes r) b (pos + 9*i) k := by
  rw [← sequence]
  change (if count != (changes r e).length then false
    else entries (updated e.writes r) b pos (changes r e)) = true ↔ _
  simp

theorem changed (ok : registers r e b pos count = true) (k : Nat) :
    unpacked r k ≠ unpacked (updated e.writes r) k ↔
      ∃ i, i < count ∧ octet b (pos+9*i) = k := by
  obtain ⟨size,values⟩ := delta.mp ok
  rw [size,← RetailDelta.exactChanges,List.mem_iff_getElem?]
  constructor
  · rintro ⟨i,h⟩
    exact ⟨i,List.getElem?_eq_some_iff.mp h |>.choose,(values i k h).2.1⟩
  · rintro ⟨i,hi,eq⟩
    have h := List.getElem?_eq_getElem hi
    rw [← eq,(values i _ h).2.1]
    exact ⟨i,h⟩

private def scan (seen : Nat) (ws : List (Nat × Nat)) : Except String Nat :=
  forIn ws seen fun (j,_) old =>
    if old.testBit j then .error "invalid register effect" else .ok (.yield (old ||| (1 <<< j)))

private theorem uniqueWrites {seen last : Nat} {ws : List (Nat × Nat)}
    (ok : scan seen ws = .ok last) :
    (ws.map Prod.fst).Nodup ∧ ∀ i ∈ ws.map Prod.fst, seen.testBit i = false := by
  induction ws generalizing seen with
  | nil => simp
  | cons p ws ih =>
    obtain ⟨j,x⟩ := p
    unfold scan at ok
    simp only [List.forIn_cons] at ok
    cases h : seen.testBit j with
    | true => rw [h] at ok; cases ok
    | false =>
      rw [h] at ok
      obtain ⟨distinct,bits⟩ := ih (seen := seen ||| (1 <<< j)) ok
      simp only [List.map_cons,List.nodup_cons,List.mem_cons]
      refine ⟨⟨?_,distinct⟩,?_⟩
      · intro hit
        have new := bits _ hit
        simp [Nat.testBit_or,Nat.testBit_shiftLeft] at new
      · intro i hit
        obtain rfl | tail := hit
        · exact h
        · have old := bits _ tail
          rw [Nat.testBit_or,Bool.or_eq_false_iff] at old
          exact old.1

theorem distinct (ok : (e.writes.map Prod.fst).Nodup) : (changes r e).Nodup := by
  unfold changes
  rw [(List.mergeSort_perm ..).nodup_iff,List.nodup_iff_pairwise_ne]
  apply List.Pairwise.filter
  rw [List.pairwise_flatMap]
  constructor
  · intro p _
    unfold RetailDelta.slots
    split <;> simp
  · rw [List.nodup_iff_pairwise_ne,List.pairwise_map] at ok
    apply ok.imp
    intro p q neq i hi j hj
    unfold RetailDelta.slots at hi hj
    split at hi <;> split at hj <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hi hj <;>
      omega

private theorem successful {α β : Type} {m : Except String α}
    {f : α → Except String β} {u : β} (h : (m >>= f) = .ok u) :
    ∃ v, m = .ok v ∧ f v = .ok u := by
  cases m with
  | error _ => cases h
  | ok v => exact ⟨v,rfl,h⟩

variable {s t : State}

private theorem keep {test : Prop} [Decidable test] {msg : String}
    {f : PUnit → Except String State}
    (h : (if test then (throw msg >>= f) else (pure PUnit.unit >>= f)) = .ok t) :
    ¬test ∧ f PUnit.unit = .ok t := by
  split at h
  · cases h
  · exact ⟨by assumption,h⟩

def first (b : ByteArray) (s : State) := s.pos + 16 + octet b (s.pos+12) + 9 * octet b (s.pos+13)
def size (b : ByteArray) (s : State) := octet b (s.pos+15)

structure Valid (b : ByteArray) (s t : State) (idx word : Nat) (e : Effect) : Prop where
  next : advance s.toState idx = some (word,e,t.toState)
  code : word = little b (s.pos+8) 4
  pc : e.next = little b s.pos 8
  data : dataMatches b (s.pos+16) (octet b (s.pos+12)) e.data
    (octet b (s.pos+13)) (octet b (s.pos+14)) = true
  writes : (e.writes.map Prod.fst).Nodup
  regs : registers (values s.regs) e b (first b s) (size b s) = true
  length : t.pos = first b s + 9 * size b s
  limit : t.pos ≤ b.size
  progress : s.pos + 28 ≤ t.pos

theorem sound (ok : step b s idx = .ok t) : ∃ word e, Valid b s t idx word e := by
  unfold step at ok
  obtain ⟨header,h1⟩ := keep ok
  obtain ⟨bounds,h2⟩ := keep h1
  obtain ⟨fetch,h3⟩ := keep h2
  cases result : advance s.toState idx with
  | none =>
    rw [result] at h3
    cases h3
  | some val =>
    obtain ⟨word,e,next⟩ := val
    rw [result] at h3
    obtain ⟨code,h4⟩ := keep h3
    obtain ⟨pc,h5⟩ := keep h4
    obtain ⟨data,h6⟩ := keep h5
    obtain ⟨slots,h7⟩ := keep h6
    obtain ⟨seen,checked,last⟩ := successful h7
    cases last
    clear ok h1 h2 h3 h4 h5 h6 h7
    change scan 0 e.writes = .ok seen at checked
    simp at bounds
    refine ⟨word,e,result,by simpa using code,by simpa using pc,by simpa using data,
      (uniqueWrites checked).1,by simpa [first,size] using slots,rfl,?_,?_⟩ <;> dsimp only <;> omega

theorem exact {word : Nat} (h : Valid b s t idx word e) :
    let r := values s.regs
    let expected := changes r e
    expected.Nodup ∧ size b s = expected.length ∧
    (∀ i k, expected[i]? = some k → Value (updated e.writes r) b (first b s + 9*i) k) ∧
    ∀ k, unpacked r k ≠ unpacked (updated e.writes r) k ↔
      ∃ i, i < size b s ∧ octet b (first b s+9*i) = k :=
  ⟨distinct h.writes,(delta.mp h.regs).1,(delta.mp h.regs).2,changed h.regs⟩

/-- The finite packet length cannot hide a missing register value behind
the default byte returned by octet beyond the end of a buffer. -/
theorem complete {word i k : Nat} (h : Valid b s t idx word e)
    (hit : (changes (values s.regs) e)[i]? = some k) :
    first b s + 9*i + 9 ≤ b.size ∧
    Value (updated e.writes (values s.regs)) b (first b s + 9*i) k := by
  obtain ⟨len,val⟩ := delta.mp h.regs
  have small : i < (changes (values s.regs) e).length :=
    (List.getElem?_eq_some_iff.mp hit).choose
  have := h.limit
  have := h.length
  exact ⟨by omega,val _ _ hit⟩

open RetailRefinement (view)
open OperationalMachine (Banks CPU)
open OperationalRetail (lift configured)
open OperationalEffects (machine cycle)
open RetailPublication (program)
open SegmentRetail (Bytes point offset)
open RetailColumns (atStep)

/-- Observation premises on one continuously replayed packet file. The
connection from the IO driver and external acquisition is separate. -/
def views (states : Nat → State) (i : Nat) := view (states i).toState

structure Run (raw : ByteArray) (states : Nat → State) (fixed : Bytes) : Prop where
  start : RetailRefinement.Valid (states 0).toState
  input : RetailSeed.Loaded (views states 0).mem
  entry : views states 0 = point fixed 0
  code : RetailTrace.Loaded RetailTraceData.pages (views states 0).mem
  seen : ∀ i, i ≤ 33 → ContinuousRetail.Snapshot (views states (offset i)) (point fixed i)
  pcs : (List.range 20069979).map (fun i => (views states i).pc.toNat) =
    RetailTrace.stream RetailTraceData.pieces
  first : (states 0).pos = 0
  last : (states 20069979).pos = raw.size
  next : ∀ i, i < 20069979 → step raw (states i) i = .ok (states (i+1))

variable {states : Nat → State} {fixed : Bytes} {x y : Banks} {i : Nat}

theorem progress (run : Run b states fixed) {i j : Nat} (ij : i ≤ j) (endBound : j ≤ 20069979) :
    (states i).pos + 28*(j-i) ≤ (states j).pos := by
  induction j with
  | zero => simp [show i = 0 by omega]
  | succ j ih =>
    by_cases eq : i = j+1
    · simp [eq]
    obtain ⟨_,_,record⟩ := sound (run.next j endBound)
    have := record.progress
    have := ih (by omega) (by omega)
    omega

/-- Header, transfer, and register records partition the entire file
into nonempty, nonoverlapping consecutive packets. -/
theorem coverage (run : Run b states fixed) {p : Nat} (bound : p < b.size) :
    ∃ i, i < 20069979 ∧ (states i).pos ≤ p ∧ p < (states (i+1)).pos ∧
      ∀ j, j < 20069979 → (states j).pos ≤ p → p < (states (j+1)).pos → j = i := by
  have find (n : Nat) (high : p < (states n).pos) :
      ∃ i, i < n ∧ (states i).pos ≤ p ∧ p < (states (i+1)).pos := by
    induction n with
    | zero => rw [run.first] at high; omega
    | succ n ih =>
      by_cases earlier : p < (states n).pos
      · obtain ⟨i,hi,l,r⟩ := ih earlier
        exact ⟨i,by omega,l,r⟩
      exact ⟨n,by omega,by omega,high⟩
  rw [← run.last] at bound
  obtain ⟨i,hi,l,r⟩ := find _ bound
  refine ⟨i,hi,l,r,?_⟩
  intro j hj a z
  by_cases left : i < j
  · have := progress (i := i+1) run left (Nat.le_of_lt hj)
    omega
  by_cases right : j < i
  · have := progress (i := j+1) run right (Nat.le_of_lt hi)
    omega
  omega

theorem advanceRun (run : Run b states fixed) :
    RetailRefinement.Run (fun i => (states i).toState) fixed := by
  refine ⟨run.start,run.input,run.entry,run.code,run.seen,run.pcs,?_⟩
  intro i hi
  obtain ⟨w,e,h⟩ := sound (run.next i hi)
  exact ⟨w,e,h.next⟩

theorem valid (run : Run b states fixed) (hi : i ≤ 20069979) :
    RetailRefinement.Valid (states i).toState := by
  induction i with
  | zero => exact run.start
  | succ j ih =>
    obtain ⟨w,e,h⟩ := sound (run.next j hi)
    exact (RetailRefinement.advanceSound (ih (by omega)) h.next).1

theorem instruction (run : Run b states fixed) (hi : i < 20069979) (initial : configured x) :
    (machine program).step (lift (views states) x i) =
      some (lift (views states) x (i+1)) ∧
    ∀ a, OperationalRetail.writes program (lift (views states) x) i a →
      RetailMonitor.permitted i a := by
  obtain ⟨w,e,h⟩ := sound (run.next i hi)
  obtain ⟨_,fetch,ok,pass,mask⟩ :=
    RetailRefinement.advanceSound (valid run (Nat.le_of_lt hi)) h.next
  have log := OperationalGuard.accepted (s := lift (views states) x i)
    RetailISA.consistent (OperationalGuard.pinned initial _) fetch ok pass
  refine ⟨congrArg Prod.snd log,?_⟩
  intro a write
  rw [OperationalRetail.writes,program,log] at write
  have head (es : List OperationalMachine.Event) :
      OperationalRetail.touched (.read (.control 27) 0 :: es) a ↔
        OperationalRetail.touched es a := by simp [OperationalRetail.touched]
  rw [head,OperationalGuard.preflightWrites] at write
  simp [OperationalRetail.touched] at write
  obtain ⟨byte,hit⟩ := write
  exact mask a byte hit

/-- No extra mapped-memory assumption. The actual advance check proves
the range and permissions of each proposal along the execution. -/
theorem reference (run : Run b states fixed) (initial : configured x) :
    OperationalRetail.Reference program (lift (views states) x) fixed :=
  ⟨funext initial.2,OperationalRetail.counters _ initial,
    fun _ hi => (instruction run hi initial).1,fun _ hi => (instruction run hi initial).2,
    run.input,run.entry,run.seen,run.code,run.pcs⟩

theorem publication (run : Run b states fixed) (initial : configured x)
    (change : HiddenState.VaryOnly HiddenRegisters.excluded x.cells y.cells) (j : Fin 96) :
    (atStep (machine program) (lift (views states) y 0) 20069979).view.mem
      (BitVec.ofNat 64 (0x330000fa0+j.val)) =
    some (RetailResult.byteAt (BlockedChain.publish
      (RetailResult.result RetailSeed.million).outcome.totals) j.val) :=
  SeededSupport.publication (OperationalRetail.transfer (a := lift (views states) y 0)
    (OperationalGuard.sourced _) (reference run initial) rfl change).1 j

theorem independent (run : Run b states fixed) (initial : configured x) (j : Fin 96) :
    (atStep (machine program) (lift (views states) x 0) 20069979).view.mem
      (BitVec.ofNat 64 (0x330000fa0+j.val)) =
    some (RetailResult.byteAt (BlockedChain.publish
      (RetailResult.result RetailSeed.million).outcome.totals) j.val) :=
  publication run initial (fun _ _ => rfl) j

#print axioms delta
#print axioms changed
#print axioms distinct
#print axioms sound
#print axioms exact
#print axioms complete
#print axioms progress
#print axioms coverage
#print axioms advanceRun
#print axioms valid
#print axioms instruction
#print axioms reference
#print axioms publication
#print axioms independent
end NiuePay.RetailPacket
