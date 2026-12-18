import PushAddress

/-!
Eight live column descriptors at the start of a push. Read and
update little-endian words in a private 192-byte header area.
Each later column sees the actual stores to earlier lengths.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Pusher
open NiuePay.Batch ColumnMemory
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option format.width 200

structure LiveHeaders (m : Memory) (p : Word) (v : Vectors) (b : Bases) : Prop where
  fit : p.toNat + 192 ≤ 2^64
  aligned : p.toNat % 8 = 0
  capacities : ∀ c, c < 8 → ∀ i, i < 8 →
    m (offset p (24*c + i)) = some (lane (BitVec.ofNat 64 (v c).cap) i)
  data : ∀ c, c < 8 → ∀ i, i < 8 →
    m (offset p (24*c + 8 + i)) = some (lane (b c) i)
  sizes : ∀ c, c < 8 → ∀ i, i < 8 →
    m (offset p (24*c + 16 + i)) = some (lane (BitVec.ofNat 64 (v c).len) i)

def writePrefix (m : Memory) (p : Word) (value : Nat → Word) : Nat → Memory
  | 0 => m
  | n+1 => write64 (writePrefix m p value n) (offset p (24*n + 16)) (value n)

def writeLengths (m : Memory) (p : Word) (value : Nat → Word) :=
  writePrefix m p value 8

variable {m : Memory} {p : Word} {v : Vectors} {b : Bases}

theorem copied (v : Vectors) (b : Bases) (m : Memory)
    (fit : p.toNat + 192 ≤ 2^64) (aligned : p.toNat % 8 = 0) :
    LiveHeaders (copyBytes moves v b m p) p v b := by
  refine ⟨fit,aligned,?_,?_,?_⟩
  · intro c hc i hi
    rw [headerByte fit _ (by omega),(layout v b c i hi).1]
  · intro c hc i hi
    rw [headerByte fit _ (by omega),(layout v b c i hi).2.1]
  · intro c hc i hi
    rw [headerByte fit _ (by omega),(layout v b c i hi).2.2]

private theorem spared (fit : p.toNat + 192 ≤ 2^64) (value : Nat → Word)
    (q : Word) (n : Nat) (hn : n ≤ 8)
    (miss : ∀ d, d < n → ¬ (p.toNat + (24*d + 16) ≤ q.toNat ∧
                            q.toNat < p.toNat + (24*d + 16) + 8)) :
    writePrefix m p value n q = m q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [writePrefix,write64,position (by omega),if_neg (miss n (by omega))]
    exact ih (by omega) fun d hd => miss d (by omega)

private theorem stored (fit : p.toNat + 192 ≤ 2^64) (value : Nat → Word)
    (c i n : Nat) (hi : i < 8) (lt : c < n) (hn : n ≤ 8) :
    writePrefix m p value n (offset p (24*c + 16 + i)) = some (lane (value c) i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [writePrefix,write64,position (by omega),position (by omega)]
    by_cases last : c = n
    · subst c
      rw [if_pos (by omega),show p.toNat + (24*n + 16 + i) - (p.toNat + (24*n + 16)) = i by omega]
    · rw [if_neg (by omega)]
      exact ih (by omega) (by omega)

private theorem readUnchanged (fit : p.toNat + 192 ≤ 2^64) (value : Nat → Word)
    (c : Nat) (hc : c < 8) (k : Nat) (lo : 24*c ≤ k) (hi : k+8 ≤ 24*c + 24)
    (x : Word) (live : ∀ i, i < 8 → m (offset p (k+i)) = some (lane x i)) :
    read64 (writePrefix m p value c) (offset p k) = some x := by
  apply littleEndian
  intro i bound
  rw [show offset (offset p k) i = offset p (k+i) by
    simp [offset,BitVec.add_assoc,BitVec.ofNat_add]]
  refine (spared fit value _ c (by omega) ?_).trans (live i bound)
  intro d hd
  rw [position (by omega)]
  omega

theorem before (h : LiveHeaders m p v b) (value : Nat → Word) (c : Nat) (hc : c < 8) :
    read64 (writePrefix m p value c) (offset p (24*c + 16)) = some (BitVec.ofNat 64 (v c).len) ∧
    read64 (writePrefix m p value c) (offset p (24*c)) = some (BitVec.ofNat 64 (v c).cap) ∧
    read64 (writePrefix m p value c) (offset p (24*c + 8)) = some (b c) := by
  exact ⟨readUnchanged h.fit value c hc _ (by omega) (by omega) _ (h.sizes c hc),
    readUnchanged h.fit value c hc _ (by omega) (by omega) _ (h.capacities c hc),
    readUnchanged h.fit value c hc _ (by omega) (by omega) _ (h.data c hc)⟩

private theorem updated (h : LiveHeaders m p v b) (out : Vectors) (value : Nat → Word)
    (capacity : ∀ c, c < 8 → (out c).cap = (v c).cap)
    (sizes : ∀ c, c < 8 → BitVec.ofNat 64 (out c).len = value c) :
    LiveHeaders (writeLengths m p value) p out b := by
  have fit := h.fit
  refine ⟨fit,h.aligned,?_,?_,?_⟩
  · intro c hc i hi
    rw [capacity c hc,writeLengths]
    refine (spared fit value _ 8 (by decide) ?_).trans (h.capacities c hc i hi)
    intro d hd
    rw [position (by omega)]
    omega
  · intro c hc i hi
    rw [writeLengths]
    refine (spared fit value _ 8 (by decide) ?_).trans (h.data c hc i hi)
    intro d hd
    rw [position (by omega)]
    omega
  · intro c hc i hi
    rw [sizes c hc]
    exact stored fit value c i 8 hi hc (by decide)

theorem headers (h : LiveHeaders m p v b) (a : Allocated v b) (ok : spare v = true) (r : Row) :
    LiveHeaders (writeLengths m p (fun c => BitVec.ofNat 64 (v c).len + 1))
      p (append stores v r) b := by
  apply updated h _ _ (fun c hc => (safe a ok r c hc).stable)
  intro c hc
  rw [(safe a ok r c hc).size,BitVec.ofNat_add]
  rfl

theorem resets (h : LiveHeaders m p v b) :
    LiveHeaders (writeLengths m p (fun _ => 0)) p (clear v) b :=
  updated h _ _ (fun _ _ => rfl) (fun _ _ => rfl)

theorem outside (fit : p.toNat + 192 ≤ 2^64) (value : Nat → Word)
    (q : Word) (miss : ¬ (ClosureMemory.vectorArea p).contains q) :
    writeLengths m p value q = m q := by
  apply spared fit value _ _ (by decide)
  intro d hd
  change ¬ (p.toNat ≤ q.toNat ∧ q.toNat < p.toNat + 192) at miss
  omega

/-- Recover the input layout consumed by the bounded adapter. -/
theorem adapter {x : DescriptorMemory.Regs} {len : Nat} (h : LiveHeaders m (x 1) v b)
    (size : ∀ c, c < 8 → (v c).len = len)
    (sep : (ClosureMemory.vectorArea (x 1)).separate (DescriptorMemory.area x)) :
    DescriptorMemory.Columns (AdapterGuard.input x) m b (DeltaStream.shape len) := by
  refine ⟨h.fit,h.aligned,sep,h.data,?_⟩
  intro c w hw i hi
  have same : c < 8 ∧ w = BitVec.ofNat 64 len := by
    match c with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => exact ⟨by decide,(Option.some.inj hw).symm⟩
    | _+8 => contradiction
  rw [same.2,← size c same.1]
  exact h.sizes c same.1 i hi

#print axioms copied
#print axioms before
#print axioms headers
#print axioms resets
#print axioms outside
#print axioms adapter
end NiuePay.A64.Deferred.Capture.Projection.Pusher
