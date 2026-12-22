import MemoryCallsBytes

/-! A part represents one AArch64_MemSingle_*__1 on the normal
little-endian path. Check the offsets as well as the widths. Both flags
are retained for comparison, and ignored by the flat memory contract. -/
namespace NiuePay.MemoryCalls.Parts
open RetailDecode (Memory cut)
open SailMemory (gather)
open Trajectory.Flat (store)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

inductive Kind where
  | byte
  | word
  | vector
  | paired
  deriving DecidableEq

def Kind.bytes : Kind → Nat
  | .byte => 1
  | .word => 8
  | _ => 16

def kind (n : Nat) (joint : Bool) : Kind :=
  if joint then .paired else if n == 1 then .byte else if n == 8 then .word else .vector

structure Part where
  offset : Nat
  bytes : Nat
  aligned : Bool
  pair : Bool
  deriving DecidableEq

def covers (i n : Nat) : List Part → Bool
  | [] => n == 0
  | p::ps => p.offset == i && decide (0 < p.bytes ∧ p.bytes ≤ n) &&
      covers (i+p.bytes) (n-p.bytes) ps

structure Single where
  part : Part
  address : Nat
  data : Nat
  deriving DecidableEq

def scatter (a v : Nat) : List Part → List Single
  | [] => []
  | p::ps => ⟨p,a+p.offset,cut v (p.bytes*8)⟩::scatter a (v >>> (p.bytes*8)) ps

def put (m : Memory) (q : Single) : Memory :=
  store m ⟨true,q.address,q.part.bytes,q.data,1⟩

def collect (m : Memory) (a : Nat) : List Part → Option Nat
  | [] => some 0
  | p::ps => do
    let lo ← gather m (a+p.offset) p.bytes
    let hi ← collect m a ps
    return join lo hi (p.bytes*8)

theorem collectEq (m : Memory) (a : Nat) {i n : Nat} {ps : List Part}
    (good : covers i n ps = true) :
    collect m a ps = gather m (a+i) n := by
  induction ps generalizing i n with
  | nil =>
    simp [covers] at good
    subst n
    rfl
  | cons p ps ih =>
    simp only [covers,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at good
    obtain ⟨⟨off,_,le⟩,rest⟩ := good
    rw [collect,off,ih rest,← Nat.add_assoc,
      ← Nat.add_sub_of_le le,adjacent m (a+i) p.bytes (n-p.bytes)]
    rw [Nat.add_sub_of_le le]

theorem replies (m : Memory) (a : Nat) {i n v : Nat} {ps : List Part}
    (good : covers i n ps = true) (reply : gather m (a+i) n = some v) :
    ∀ q ∈ scatter a v ps, gather m q.address q.part.bytes = some q.data := by
  induction ps generalizing i n v with
  | nil => simp [scatter]
  | cons p ps ih =>
    simp only [covers,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at good
    obtain ⟨⟨off,_,le⟩,rest⟩ := good
    rw [← Nat.add_sub_of_le le,adjacent] at reply
    obtain ⟨lo,low,h⟩ := Option.bind_eq_some_iff.mp reply
    obtain ⟨hi,high,result⟩ := Option.bind_eq_some_iff.mp h
    cases result
    have halvesEq := halves _ hi _ (fits low)
    rw [Nat.add_assoc] at high
    simp only [scatter,List.mem_cons,halvesEq]
    intro q member
    rcases member with rfl | tail
    · simpa only [off] using low
    · exact ih rest high q tail

theorem scatterEq (m : Memory) (a v : Nat) {i n : Nat} {ps : List Part}
    (good : covers i n ps = true) :
    (scatter a v ps).foldl put m = store m ⟨true,a+i,n,v,1⟩ := by
  induction ps generalizing i n v m with
  | nil =>
    simp [covers] at good
    subst n
    funext k
    simp [scatter,store]
    omega
  | cons p ps ih =>
    simp only [covers,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at good
    obtain ⟨⟨off,_,le⟩,rest⟩ := good
    rw [scatter,List.foldl_cons,ih _ _ rest]
    funext k
    simp only [put,store,off]
    by_cases hi : a+(i+p.bytes) ≤ k ∧ k < a+(i+p.bytes)+(n-p.bytes)
    · rw [if_pos hi,if_pos (by omega),highByte]
      rw [show p.bytes+(k-(a+(i+p.bytes))) = k-(a+i) by omega]
    · rw [if_neg hi]
      by_cases lo : a+i ≤ k ∧ k < a+i+p.bytes
      · rw [if_pos lo,if_pos (by omega),lowByte _ _ _ (by omega)]
      · rw [if_neg lo,if_neg (by omega)]

theorem confined (a v : Nat) {i n : Nat} {ps : List Part} (good : covers i n ps = true) :
    ∀ q ∈ scatter a v ps, a+i ≤ q.address ∧ 0 < q.part.bytes ∧
      q.address+q.part.bytes ≤ a+i+n := by
  induction ps generalizing i n v with
  | nil => simp [scatter]
  | cons p ps ih =>
    simp only [covers,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at good
    obtain ⟨⟨off,pos,le⟩,rest⟩ := good
    intro q member
    rw [scatter,List.mem_cons] at member
    rcases member with rfl | tail
    · simp only [off]
      omega
    · have := ih _ rest q tail
      omega

#print axioms collectEq
#print axioms replies
#print axioms scatterEq
#print axioms confined
end NiuePay.MemoryCalls.Parts
