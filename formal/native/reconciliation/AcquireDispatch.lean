import AcquireFrame
import AcquireGrow

/-!
Interpret the fresh reservation guards and the three result conventions.
The count column uses a separate reserve function, and the fourth
column tests only bit zero of the tag.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Acquire
open NiuePay.Batch ColumnMemory DescriptorMemory
set_option maxRecDepth 12288
set_option maxHeartbeats 1800000
set_option format.width 200

def alignedWord (k : Nat) := BitVec.ofNat 64 (width k)
def request (n k : Nat) := BitVec.ofNat 64 (n * width k)

-- The first four calls use known fresh arguments. The fifth tests the
-- count capacity with X1 = 0. The last three use the stored length.
def argumentsAt (m : Memory) (p : Word) (n c : Nat) : Option (Word × Word × Word) := do
  let count := BitVec.ofNat 64 n
  if c < 4 then return (0,alignedWord c,count)
  else
    let prev ← read64 m (offset p (24*c))
    let len ← if c = 4 then some 0 else read64 m (offset p (24*c+16))
    if count ≤ prev - len ∨ 2^64 ≤ count.toNat + len.toNat then none
    else
      let data ← read64 m (offset p (24*c+8))
      return (prev,data,count + len)

-- The out-of-line reserve returns X0 = -1 on success. On failure its
-- pair of return registers is moved to D0 and the high lane of Q0.
def unpack (k : Nat) (r : Word × Word × Word) : Option (Word × Word) :=
  let (tag,lo,hi) := r
  if k = 4 then
    let x0 := if tag = 1 then lo else (-1)
    if x0 + 1 = 0 then none else some (x0,hi)
  else if k = 3 then
    if tag.getLsbD 0 then some (lo,hi) else none
  else if tag = 1 then some (lo,hi) else none

variable {m : Memory} {p : Word} {n k : Nat} {b : Bases}

theorem argumentsReady (h : Grid m p n k b) (pos : 0 < n)
    (bound : n ≤ 65535) (hk : k < 8) :
    argumentsAt m p n k = some (0,alignedWord k,BitVec.ofNat 64 n) := by
  have value : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have ne : ¬ BitVec.ofNat 64 n ≤ (0 : Word) := by
    rw [BitVec.le_def,value]
    change ¬n ≤ 0
    omega
  obtain ⟨size,ptr,len⟩ := h.empty hk
  rw [argumentsAt]
  dsimp only
  split
  · rfl
  · simp only [size,len,ite_self,Option.bind_eq_bind,Option.bind_some,
      value,ptr]
    have guard : ¬(BitVec.ofNat 64 n ≤ (0 : Word) - 0 ∨ 2^64 ≤ n + (0 : Word).toNat) := by
      change ¬(BitVec.ofNat 64 n ≤ (0 : Word) ∨ 2^64 ≤ n + 0)
      exact fun h => h.elim ne (by omega)
    rw [if_neg guard]
    change some ((0 : Word),alignedWord k,BitVec.ofNat 64 n + 0) = _
    exact congrArg (fun t => some ((0 : Word),alignedWord k,t)) (BitVec.add_zero (BitVec.ofNat 64 n))

theorem zeroLength (h : Grid m p 0 0 b) (hc : k < 8) :
    read64 m (offset p (24*k)) = some 0 ∧
    read64 m (offset p (24*k+16)) = some 0 ∧
    (0 : Word) ≤ (0 : Word) - 0 := by
  obtain ⟨a,_,t⟩ := h k hc
  exact ⟨by simpa [cap] using a.load,t.load,by decide⟩

theorem unpacks (n k : Nat) :
    unpack k (1,alignedWord k,request n k) = some (alignedWord k,request n k) := by
  by_cases h : k = 4
  · subst k
    rfl
  · by_cases h' : k = 3
    · subst k
      rfl
    · simp [unpack,h,h']

theorem normal (k : Nat) (a t : Word) : unpack k (0,a,t) = none := by
  unfold unpack
  dsimp only
  split
  · rw [if_neg (by decide : ¬ (0 : Word) = 1),if_pos (by decide)]
  · split <;> rfl

theorem requestSize (pos : 0 < n) (bound : n ≤ 65535) (k : Nat) :
    (request n k).toNat = n * width k ∧
    (finishRoute (growArgs n k)).2 = request n k := by
  obtain ⟨_,_,_,top⟩ := sizeBounds pos bound k
  refine ⟨?_,?_⟩
  · rw [request,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  · rw [routed pos bound k]; rfl

#print axioms argumentsReady
#print axioms zeroLength
#print axioms unpacks
#print axioms normal
#print axioms requestSize
end NiuePay.A64.Deferred.Capture.Projection.Acquire
