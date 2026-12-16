import AcquireTypes

/-!
Words 174 through 191 of scratch. Each LDUR pair reads two adjacent
16-byte chunks of the live headers at SP+8. STP places both chunks
at the corresponding offset from X0. Each pair reads the memory left
by the preceding stores.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Acquire
open NiuePay.Batch ColumnMemory
set_option maxRecDepth 12288
set_option maxHeartbeats 1800000
set_option format.width 200

def copyWords : List Nat := [
  0x3cc883e0,0x3cc983e1,0xad040400,
  0x3cca83e0,0x3ccb83e1,0xad050400,
  0x3cc483e0,0x3cc583e1,0xad020400,
  0x3cc683e0,0x3cc783e1,0xad030400,
  0x3cc083e0,0x3cc183e1,0xad000400,
  0x3cc283e0,0x3cc383e1,0xad010400]

private def order := moves.map Prod.fst

private def ldur (d n : Nat) := 0x3cc00000 + n*4096 + 31*32 + d

private def group (k : Nat) :=
  [ldur 0 (8+k), ldur 1 (24+k), 0xad000000 + k/16*32768 + 1024]

theorem matched :
    copyWords = order.flatMap group ∧ copyWords.length = 18 ∧
    moves = order.map (fun k => (k,k)) := by decide +kernel

-- Accept only this form of LDUR Q0, LDUR Q1, STP Q0 Q1. Reconstruct
-- all operands from the nonnegative, scaled displacement of the store.
private def decode : List Nat → Option (List Nat)
  | [] => some []
  | a::b::c::rest => do
    let k := c / 32768 % 128 * 16
    if k + 32 ≤ 192 ∧ [a,b,c] = group k then
      let tail ← decode rest
      return k::tail
    else none
  | _ => none

theorem decoded : decode copyWords = some order := by decide +kernel

private theorem flat (p : Word) (i j : Nat) :
    offset (offset p i) j = offset p (i+j) := by
  simp [offset,BitVec.add_assoc,BitVec.ofNat_add]

theorem sources (sp : Word) (k : Nat) :
    offset (offset sp 8) k = offset sp (8+k) ∧
    offset (offset sp 8) (k+16) = offset sp (24+k) := by
  rw [flat,flat,show 8 + (k+16) = 24+k by omega]
  exact ⟨rfl,rfl⟩

private def transfer (src dst : Word) (prev : Memory) (k : Nat) : Memory :=
  let q0 := fun i => prev (offset (offset src k) i)
  let q1 := fun i => prev (offset (offset src (k+16)) i)
  let base := (offset dst k).toNat
  fun q => if base ≤ q.toNat ∧ q.toNat < base + 32 then
    let i := q.toNat - base
    if i < 16 then q0 i else q1 (i-16)
  else prev q

def copy (m : Memory) (src dst : Word) : Memory := order.foldl (transfer src dst) m

def runCopy (words : List Nat) (m : Memory) (sp x0 : Word) : Option Memory :=
  (decode words).map fun ops => ops.foldl (transfer (offset sp 8) x0) m

theorem executed (m : Memory) (sp x0 : Word) :
    runCopy copyWords m sp x0 = some (copy m (offset sp 8) x0) := by
  rw [runCopy,decoded]
  rfl

private theorem valid : ∀ k ∈ order, k + 32 ≤ 192 := by
  simp [order,moves]

private def Hit (j k : Nat) := k ≤ j ∧ j < k + 32

private theorem covered (j : Nat) (hj : j < 192) : ∃ k ∈ order, Hit j k := by
  simp only [order,moves,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false,
    or_and_right,exists_or,exists_eq_left,Hit]
  omega

private def Preserves (m prev : Memory) (dst : Word) :=
  ∀ q : Word, q.toNat < dst.toNat ∨ dst.toNat + 192 ≤ q.toNat → prev q = m q

variable {src dst : Word} {m prev : Memory}

private theorem preserve {k : Nat} (fit : dst.toNat + 192 ≤ 2^64)
    (keep : Preserves m prev dst) (ok : k + 32 ≤ 192) :
    Preserves m (transfer src dst prev k) dst := by
  intro q away
  simp only [transfer]
  rw [position (by omega),if_neg (by omega)]
  exact keep q away

theorem untouched (m : Memory) (fit : dst.toNat + 192 ≤ 2^64) {q : Word}
    (away : q.toNat < dst.toNat ∨ dst.toNat + 192 ≤ q.toNat) :
    copy m src dst q = m q := by
  suffices ∀ ops : List Nat, (∀ k ∈ ops, k + 32 ≤ 192) →
      ∀ prev, Preserves m prev dst → Preserves m (ops.foldl (transfer src dst) prev) dst from
    this order valid m (fun _ _ => rfl) q away
  intro ops
  induction ops with
  | nil => exact fun _ _ h => h
  | cons k ops ih =>
    intro all prev keep
    exact ih (fun o h => all o (List.mem_cons_of_mem _ h)) _
      (preserve fit keep (all k List.mem_cons_self))

private theorem written (fit : dst.toNat + 192 ≤ 2^64) (apart : src.toNat + 192 ≤ dst.toNat)
    (j : Nat) (hj : j < 192) (ops : List Nat) (ok : ∀ k ∈ ops, k + 32 ≤ 192)
    (keep : Preserves m prev dst)
    (prior : (∃ k ∈ ops, Hit j k) ∨ prev (offset dst j) = m (offset src j)) :
    ops.foldl (transfer src dst) prev (offset dst j) = m (offset src j) := by
  induction ops generalizing prev with
  | nil => simpa using prior
  | cons k ops ih =>
    have current := ok k List.mem_cons_self
    apply ih (fun o h => ok o (List.mem_cons_of_mem _ h)) (preserve fit keep current)
    by_cases hit : Hit j k
    · right
      unfold Hit at hit
      have same := keep (offset src j) (Or.inl (by rw [position (by omega)]; omega))
      simp only [transfer]
      rw [position (by omega),position (by omega),if_pos (by omega)]
      split
      · rw [flat,show k + (dst.toNat + j - (dst.toNat + k)) = j by omega]
        exact same
      · rw [flat,show k + 16 + (dst.toNat + j - (dst.toNat + k) - 16) = j by omega]
        exact same
    · rcases prior with ⟨other,mem,seen⟩|done
      · rcases List.mem_cons.mp mem with eq|later
        · exact (hit (eq ▸ seen)).elim
        · exact .inl ⟨other,later,seen⟩
      · right
        unfold Hit at hit
        simp only [transfer]
        rw [position (by omega),position (by omega),if_neg (by omega)]
        exact done

theorem copyByte (m : Memory) (fit : dst.toNat + 192 ≤ 2^64)
    (apart : src.toNat + 192 ≤ dst.toNat) (j : Nat) (hj : j < 192) :
    copy m src dst (offset dst j) = m (offset src j) :=
  written fit apart j hj order valid (fun _ _ => rfl) (.inl (covered _ hj))

theorem copied {v : Vectors} {m : Memory} {b : Bases} (live : Pusher.LiveHeaders m src v b)
    (fit : dst.toNat + 192 ≤ 2^64) (aligned : dst.toNat % 8 = 0)
    (apart : src.toNat + 192 ≤ dst.toNat) : Pusher.LiveHeaders (copy m src dst) dst v b := by
  refine ⟨fit,aligned,?_,?_,?_⟩
  · intro c hc i hi
    rw [copyByte m fit apart _ (by omega)]
    exact live.capacities c hc i hi
  · intro c hc i hi
    rw [copyByte m fit apart _ (by omega)]
    exact live.data c hc i hi
  · intro c hc i hi
    rw [copyByte m fit apart _ (by omega)]
    exact live.sizes c hc i hi

#print axioms matched
#print axioms decoded
#print axioms sources
#print axioms executed
#print axioms untouched
#print axioms copyByte
#print axioms copied
end NiuePay.A64.Deferred.Capture.Projection.Acquire
