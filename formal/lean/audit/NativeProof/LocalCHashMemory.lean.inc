import LocalCStored
import LocalCTestSafety
import LocalLookup

/-!
Direct caller hash computation. The two automatic size_t objects
are backed by ordinary, visible eight-byte slots. A write through
either slot must not disturb the key, its payload, or the other
slot. The key descriptor and its payload are read-only here.
-/
namespace NativeProof.LocalCHash
open LocalCFrame (Memory Visible Byte Cell Action Effect Region inside covered
  permit window initialized plan target evaluate install)
open LocalCTest (bytes word little)
open LocalCMove (Public Writable)
open LocalCStored (Address Writes)

def octets : Nat → Nat → List Byte
  | 0, _ => []
  | count+1, n => Fin.ofNat 256 n :: octets count (n/256)

def encode (n : Nat) := octets 8 n

def write (addr n : Nat) : Action := .store addr (encode n)

def increment (addr : Nat) : Action :=
  .update addr 8 (fun xs => encode (little xs + 1)) false

theorem octetSize (count n : Nat) : (octets count n).length = count := by
  induction count generalizing n with
  | zero => rfl
  | succ count ih => simp [octets, ih]

theorem encodeSize (n : Nat) : (encode n).length = 8 := octetSize 8 n

theorem decodeOctets (count n : Nat) (small : n < 256 ^ count) :
    little (octets count n) = n := by
  induction count generalizing n with
  | zero =>
    simp at small
    rw [show n = 0 by omega]
    rfl
  | succ count ih =>
    rw [Nat.pow_succ] at small
    change (Fin.ofNat 256 n).val + 256 * little (octets count (n / 256)) = n
    rw [ih _ (by omega), Fin.val_ofNat]
    omega

theorem decoded {n : Nat} (small : n < 2^64) : little (encode n) = n :=
  decodeOctets 8 n small

def readEffect (m : Memory) (a n : Nat) :=
  plan (.load a n) (window m ⟨a,n⟩)

variable {v : Visible} {m u : Memory} {a b n x y : Nat}

theorem wordLoad (h : word v m a n = some x) :
    let e := readEffect m a n
    permit v .program (.load a n) = true ∧
    evaluate m (.load a n) = some e ∧ install m (.load a n) e = m ∧
    little e.reads = x := by
  unfold word bytes at h
  split at h
  · rename_i ok
    obtain ⟨publicRead, live⟩ := Bool.and_eq_true_iff.mp ok
    refine ⟨Bool.and_eq_true_iff.mpr ⟨publicRead, rfl⟩, ?_, ?_, Option.some.inj h⟩
    · simp [evaluate, LocalCFrame.source, target, live, LocalCFrame.legal, plan, readEffect]
      simp [window]
    · funext j
      simp [install, target, inside]
  · contradiction

theorem wordWritable (h : word v m a n = some x) : Writable m a n := by
  unfold word bytes at h
  split at h
  · rename_i ok
    have live := (Bool.and_eq_true_iff.mp ok).2
    intro i hi dead
    have yes := List.all_eq_true.mp live (m (a+i))
      (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)
    simp [dead,initialized] at yes
  · contradiction

theorem wordVisible (h : word v m a n = some x) : Public v a n := by
  have pub := (Bool.and_eq_true_iff.mp (wordLoad h).1).1
  intro i hi
  exact (LocalCFrame.covered_iff ..).mp pub _ (by
    change a ≤ a+i ∧ a+i < a+n
    omega)

def Separate (a b n : Nat) := n = 0 ∨ a+8 ≤ b ∨ b+n ≤ a

def unchanged (a : Nat) (m u : Memory) := ∀ j, ¬inside ⟨a,8⟩ j → u j = m j

theorem stableWord (same : unchanged a m u) (apart : Separate a b n)
    (h : word v m b n = some x) : word v u b n = some x := by
  have eq : window u ⟨b,n⟩ = window m ⟨b,n⟩ := by
    apply List.ext_getElem
    · simp [window]
    · intro i _ hi
      simp [window] at hi ⊢
      apply same
      unfold Separate at apart
      change ¬(a ≤ b+i ∧ b+i < a+8)
      omega
  simpa only [word, bytes, eq] using h

structure Stored (v : Visible) (m : Memory) (addr value : Nat) (op : Action)
    (out : Memory) (e : Effect) : Prop where
  allowed : permit v .program op = true
  step : evaluate m op = some e
  memory : install m op e = out
  written : word v out addr 8 = some value
  same : unchanged addr m out

theorem assigned {op : Action} {e : Effect} (w : Writes a op)
    (dest : Public v a 8) (small : x < 2^64) (got : evaluate m op = some e)
    (writes : e.writes = (encode x).map Cell.byte) :
    Stored v m a x op (install m op e) e := by
  have same : window (install m op e) ⟨a,8⟩ = (encode x).map Cell.byte := by
    apply List.ext_getElem
    · simp [window, encodeSize]
    · intro i hi _
      simp [window] at hi
      have bound : i < (encode x).length := by rwa [encodeSize]
      simp [window, install, LocalCStored.destination w, inside, hi, writes,
        List.getElem?_eq_getElem bound]
  have publicWrite : covered v ⟨a,8⟩ true = true := by
    simp only [covered, List.all_eq_true, List.mem_range, beq_iff_eq]
    exact dest
  refine ⟨LocalCStored.permission w dest, got, rfl, ?_, ?_⟩
  · have idByte : LocalCFrame.value ∘ Cell.byte = id := rfl
    simp [word, bytes, same, publicWrite, List.all_eq_true, initialized, idByte, decoded small]
  · intro j hj
    simp only [install, LocalCStored.destination w, if_neg hj]

private theorem validTarget {op : Action} (w : Writes a op) (dest : Writable m a 8) :
    (window m (target op)).all (LocalCFrame.writable op) = true := by
  apply List.all_eq_true.mpr
  rw [LocalCStored.destination w]
  intro cell hc
  obtain ⟨i,h,rfl⟩ := List.mem_map.mp hc
  have ok := dest i (List.mem_range.mp h)
  cases w <;> simp [LocalCFrame.writable, ok]

theorem assign (publicWrite : Public v a 8) (dest : Writable m a 8) (small : x < 2^64) :
    ∃ u e, Stored v m a x (write a x) u e := by
  have w : Writes a (write a x) := .store (encodeSize x)
  have tgt := validTarget w dest
  let e := plan (write a x) []
  have step : evaluate m (write a x) = some e := by
    rw [evaluate, tgt]
    simp [LocalCFrame.legal, write, LocalCFrame.source, plan, target, e, window]
  exact ⟨_, _, assigned w publicWrite small step rfl⟩

theorem advance (h : word v m a 8 = some x) (small : x+1 < 2^64) :
    ∃ u e, Stored v m a (x+1) (increment a) u e ∧ e.result = .bytes (encode (x+1)) := by
  have w : Writes a (increment a) := .update _ _
  have tgt := validTarget w (wordWritable h)
  have old : little ((window m ⟨a,8⟩).map LocalCFrame.value) = x := (wordLoad h).2.2.2
  have live : (window m ⟨a,8⟩).all initialized = true := by
    unfold word bytes at h
    split at h
    · rename_i good
      exact (Bool.and_eq_true_iff.mp good).2
    · cases h
  let e := plan (increment a) (window m ⟨a,8⟩)
  have step : evaluate m (increment a) = some e := by
    rw [evaluate, tgt]
    simp [increment, LocalCFrame.source, LocalCFrame.legal, live, plan, target, encodeSize, e]
  have writes : e.writes = (encode (x+1)).map Cell.byte := by simp [e, increment, plan, old]
  exact ⟨_, _, assigned w (wordVisible h) small step writes, by simp [e, increment, plan, old]⟩

run_cmd do
  checkNativeProofAxioms ``octetSize
  checkNativeProofAxioms ``encodeSize
  checkNativeProofAxioms ``decodeOctets
  checkNativeProofAxioms ``decoded
  checkNativeProofAxioms ``wordLoad
  checkNativeProofAxioms ``wordWritable
  checkNativeProofAxioms ``wordVisible
  checkNativeProofAxioms ``stableWord
  checkNativeProofAxioms ``assigned
  checkNativeProofAxioms ``assign
  checkNativeProofAxioms ``advance

end NativeProof.LocalCHash
