import Host
import Makoto.V2

/-! Integer-list interpretation of every abstract host buffer operation.
    Compare the signed endpoints before computing a splice. A valid window
    may change even when the operation reports an error. -/
namespace Makoto.S1.HostBuffers
open Host
set_option autoImplicit false

variable {X : Type}

def integers (bs : Bytes) : List Int := bs.map fun b => (b.val : Int)

def BytesOK (xs : List Int) : Prop :=
  ∀ i : Int, 0 ≤ i → i < Seq.len xs → 0 ≤ Seq.get xs i ∧ Seq.get xs i ≤ 255

def span (c : Call X) (old : List Int) : Int × Int :=
  endpoints old.length c.start c.n (shape c.op).window

def Guard (old : List Int) (w : Int × Int) : Prop :=
  0 ≤ w.1 ∧ w.1 ≤ w.2 ∧ w.2 ≤ Seq.len old

/-- The caller sees the complete buffer and a signed return value.
    The auxiliary witness is the content of the requested window when
    the guard holds. Its length is independent of the return value. -/
structure Facts (obs : Observe X) (c : Call X) (old current written : List Int) (z : Int) : Prop where
  signed : -9223372036854775808 ≤ z ∧ z ≤ 9223372036854775807
  range : (-4095 ≤ z ∧ z ≤ -1) ∨ success old.length c.n z (shape c.op).status
  sameLength : Seq.len current = Seq.len old
  bytes : BytesOK current
  fresh : BytesOK written
  splice : let w := span c old
           Guard old w → Seq.len written = w.2 - w.1 ∧ current = V2.list_splice old w.1 w.2 written
  invalid : ¬Guard old (span c old) → current = old ∧ z < 0
  frame : ∀ i : Int, i < (span c old).1 ∨ (span c old).2 ≤ i → Seq.get current i = Seq.get old i
  observed : deterministic (shape c.op).window = true → 0 ≤ z → written = integers (obs c.op c.inputs)
  wipe : (shape c.op).window = .wipe →
    z = 0 ∧ written = List.replicate old.length 0 ∧ current = List.replicate old.length 0

theorem byteRange (bs : Bytes) : BytesOK (integers bs) := by
  intro i nonneg bound
  simp only [Seq.len,integers,List.length_map] at bound
  have idx : i.toNat < bs.length := by omega
  simp only [Seq.get,if_pos nonneg,List.getD_eq_getElem?_getD,integers,
    List.getElem?_map,List.getElem?_eq_getElem idx,Option.map_some,Option.getD_some]
  have := bs[i.toNat].isLt
  omega

private theorem injective {bs ys : Bytes} (h : integers bs = integers ys) : bs = ys := by
  induction bs generalizing ys with
  | nil => simpa [integers] using h.symm
  | cons b bs ih =>
    cases ys with
    | nil => simp [integers] at h
    | cons y ys =>
      simp only [integers,List.map_cons,List.cons.injEq,Int.ofNat_inj] at h
      rw [Fin.ext h.1,ih h.2]

private theorem represent {xs : List Int} (h : BytesOK xs) : ∃ bs, integers bs = xs := by
  have members : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 255 := by
    intro x mem
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem mem
    have bounds := h i (by omega) (by simpa [Seq.len] using hi)
    simpa [Seq.get,List.getD_eq_getElem?_getD,hi] using bounds
  clear h
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    have b := members x (.head _)
    obtain ⟨bs,eq⟩ := ih (fun y mem => members y (.tail _ mem))
    refine ⟨⟨x.toNat,by omega⟩::bs,?_⟩
    change (x.toNat : Int) :: integers bs = x :: xs
    rw [Int.toNat_of_nonneg b.1,eq]

theorem mappedSplice (bs ys : Bytes) (w : Int × Int) :
    integers (Host.splice bs w ys) = V2.list_splice (integers bs) w.1 w.2 (integers ys) := by
  simp [integers,Host.splice,V2.list_splice,List.map_take,List.map_drop]

variable {obs : Observe X} {c : Call X} {s t : State} {r : Reply}

private theorem spanEq : span c (integers s.buf) = bounds c s := by
  simp [span,integers,bounds]

private theorem guardEq : Guard (integers s.buf) (span c (integers s.buf)) ↔
    Inside (bounds c s) s.buf.length := by
  rw [spanEq]
  simp [Guard,Seq.len,integers,Inside]

/-- No assumptions on the operation, its arguments, buffer length or
    the sign of the status beyond the host admission rule. -/
theorem hostFacts (h : Admitted obs c s r) :
    Facts obs c (integers s.buf) (integers (applyReply c s r).buf) (integers r.written) r.status := by
  obtain ⟨⟨signed,range⟩,_,wipe,_,_,invalid,_⟩ := Host.generates h
  obtain ⟨same,frame⟩ := Host.frame h
  refine ⟨signed,?_,?_,byteRange _,byteRange _,?_,?_,?_,?_,?_⟩
  · simpa only [integers,List.length_map] using range
  · simpa only [Seq.len,integers,List.length_map] using congrArg Int.ofNat same
  · dsimp only
    intro ok
    have inside := guardEq.mp ok
    have count := (if_pos inside).mp h.2.1
    have eq : (applyReply c s r).buf = Host.splice s.buf (bounds c s) r.written := if_pos inside
    rw [spanEq,eq,mappedSplice]
    exact ⟨by simpa only [Seq.len,integers,List.length_map] using count,rfl⟩
  · intro bad
    obtain ⟨eq,neg⟩ := invalid (mt guardEq.mpr bad)
    exact ⟨congrArg integers eq,neg⟩
  · intro i out
    by_cases lo : 0 ≤ i
    · rw [spanEq] at out
      have eq := frame i.toNat (by rw [Int.toNat_of_nonneg lo]; exact out)
      simp only [Seq.get,if_pos lo,List.getD_eq_getElem?_getD,integers,List.getElem?_map,eq]
    · simp only [Seq.get,if_neg lo]
  · intro det ok
    exact congrArg integers (h.2.2.1 det ok)
  · intro which
    obtain ⟨status,written⟩ := h.2.2.2 which
    exact ⟨status,by simp [integers,written],by simp [integers,(wipe which).2]⟩

/-- The integer representation also determines the actual copy-out.
    This direction rules out any additional changes to the buffer. -/
theorem exactBuffer {current : List Int} :
    Facts obs c (integers s.buf) current (integers r.written) r.status ↔
      Admitted obs c s r ∧ current = integers (applyReply c s r).buf := by
  constructor
  · intro h
    refine ⟨⟨⟨h.signed,?_⟩,?_,?_,?_⟩,?_⟩
    · simpa only [integers,List.length_map] using h.range
    · split
      · rename_i inside
        have count := (h.splice (guardEq.mpr inside)).1
        rw [spanEq] at count
        simpa only [Seq.len,integers,List.length_map] using count
      · rename_i outside
        exact (h.invalid (mt guardEq.mp outside)).2
    · intro det ok
      exact injective (h.observed det ok)
    · intro wipe
      obtain ⟨status,written,_⟩ := h.wipe wipe
      exact ⟨status,injective (by simpa [integers] using written)⟩
    · by_cases ok : Guard (integers s.buf) (span c (integers s.buf))
      · simpa only [spanEq,applyReply,if_pos (guardEq.mp ok),mappedSplice] using (h.splice ok).2
      · simpa only [applyReply,if_neg (mt guardEq.mpr ok)] using (h.invalid ok).1
  · rintro ⟨h,rfl⟩
    exact hostFacts h

/-- The existential list is exactly the fresh output in the abstract
    operation. A byte-range proof recovers a concrete reply from it. -/
theorem exactOutcome :
    (operation obs c).run s (.ok t) ↔
      ∃ written : List Int, Facts obs c (integers s.buf) (integers t.buf) written t.status := by
  constructor
  · rintro ⟨r,h,eq⟩
    cases eq
    exact ⟨_,hostFacts h⟩
  · rintro ⟨written,h⟩
    obtain ⟨bs,rfl⟩ := represent h.fresh
    obtain ⟨ok,eq⟩ := (exactBuffer (s := s) (r := ⟨t.status,bs⟩)).mp h
    refine ⟨_,ok,?_⟩
    have same : t = applyReply c s ⟨t.status,bs⟩ :=
      congrArg (fun buf => State.mk t.status buf) (injective eq)
    exact congrArg _ same

/-- A machine-sized slice on entry remains machine-sized. This is a
    caller premise because abstract buffers have unbounded lengths. -/
theorem Facts.sliceBound {old current written : List Int} {z : Int}
    (h : Facts obs c old current written z) (small : Seq.len old ≤ 18446744073709551615) :
    0 ≤ Seq.len current ∧ Seq.len current ≤ 18446744073709551615 ∧ BytesOK current := by
  exact ⟨by simp [Seq.len],by rw [h.sameLength]; exact small,h.bytes⟩

section Controls

private def sample : Observe Unit := fun _ _ => []
private def initial : State := ⟨0,[1,2,3,4]⟩
private def readTwo : Call Unit := ⟨.read,1,2,()⟩

/-- The window is the requested interval [1,3), even when the returned
    count is one or the status indicates failure. -/
theorem shortRead :
    Admitted sample readTwo initial ⟨1,[8,9]⟩ ∧
    integers (applyReply readTwo initial ⟨1,[8,9]⟩).buf = [1,8,9,4] ∧
    Admitted sample readTwo initial ⟨-1,[8,9]⟩ ∧
    integers (applyReply readTwo initial ⟨-1,[8,9]⟩).buf = [1,8,9,4] ∧
    ¬Admitted sample readTwo initial ⟨1,[8]⟩ ∧
    ¬Admitted sample readTwo initial ⟨3,[8,9]⟩ := by
  simp [Admitted,readTwo,initial,rangeOK,bounds,shape,endpoints,Inside,deterministic,success,
    applyReply,Host.splice,integers] <;> decide

/-- A request extending past the end needs an error. A negative signed
    endpoint likewise fails the guard before any conversion to Nat. -/
theorem invalidWindows :
    Admitted sample ⟨.readAt,3,2,()⟩ initial ⟨-1,[8,9]⟩ ∧
    integers (applyReply ⟨.readAt,3,2,()⟩ initial ⟨-1,[8,9]⟩).buf = [1,2,3,4] ∧
    ¬Admitted sample ⟨.readAt,3,2,()⟩ initial ⟨0,[8,9]⟩ ∧
    ¬Guard [1,2,3,4] (endpoints 4 0 15 .decrypt) := by
  simp [Admitted,initial,rangeOK,bounds,shape,endpoints,Inside,deterministic,success,
    applyReply,integers,Guard,Seq.len] <;> decide

/-- A wipe requires zeros and success. Ordinary window length and status
    constraints alone would also permit the last two replies. -/
theorem wipeOnly :
    Admitted sample ⟨.wipe,0,0,()⟩ initial ⟨0,[0,0,0,0]⟩ ∧
    ¬Admitted sample ⟨.wipe,0,0,()⟩ initial ⟨0,[0,0,0,1]⟩ ∧
    ¬Admitted sample ⟨.wipe,0,0,()⟩ initial ⟨-1,[0,0,0,0]⟩ := by
  simp [Admitted,initial,rangeOK,bounds,shape,endpoints,Inside,deterministic,success] <;> decide

/-- An invented out-of-range witness cannot explain an abstract outcome. -/
theorem noBadWitness (current : List Int) (z : Int) :
    ¬Facts obs c (integers s.buf) current [0,256] z := by
  intro h
  have : (256 : Int) ≤ 255 := (h.fresh 1 (by decide) (by decide)).2
  omega

end Controls

#print axioms shortRead
#print axioms invalidWindows
#print axioms wipeOnly
#print axioms noBadWitness
#print axioms Facts.sliceBound
#print axioms hostFacts
#print axioms exactBuffer
#print axioms exactOutcome
end Makoto.S1.HostBuffers
