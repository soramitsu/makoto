import MemoryCalls

/-! Little-endian words and two-call accesses on a stable flat byte map.
The second call starts immediately after the first, with no reversed
indices. Stores use successive map updates, including at unaligned bases. -/
namespace NiuePay.MemoryCalls
open RetailDecode (Registers Memory Effect Transfer cut)
open SailMemory (Plan gather)
open Trajectory (octet)
open SailControl (trunc)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

theorem halves (lo hi bits : Nat) (small : lo < 2^bits) :
    cut (join lo hi bits) bits = lo ∧ join lo hi bits >>> bits = hi := by
  simp only [trunc,join,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,
    Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt small,
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt small,Nat.zero_add,and_self]

theorem fits {m : Memory} {a n v : Nat} (got : gather m a n = some v) : v < 2^(n*8) := by
  induction n generalizing v with
  | zero => cases got; decide
  | succ n ih =>
    rw [gather] at got
    obtain ⟨b,_,step⟩ := Option.bind_eq_some_iff.mp got
    by_cases small : b < 256
    · simp only [small,guard,if_true,Option.pure_def,bind,Option.bind_some] at step
      obtain ⟨u,low,had⟩ := Option.bind_eq_some_iff.mp step
      cases had
      have lo := ih low
      have h := Nat.mul_le_mul_right (2^(n*8)) (show b ≤ 255 by omega)
      rw [Nat.shiftLeft_eq, Nat.mul_comm 8 n,Nat.succ_mul n 8,Nat.pow_add]
      omega
    simp [guard,small,failure] at step

theorem adjacent (m : Memory) (a n k : Nat) :
    gather m a (n+k) = (do
      let x ← gather m a n
      let y ← gather m (a+n) k
      return join x y (n*8)) := by
  induction k with
  | zero => cases gather m a n <;> simp [gather,join]
  | succ k ih =>
    rw [Nat.add_succ,gather,ih]; simp only [gather,Nat.add_assoc]
    cases h : m (a+(n+k)) with
    | none => cases gather m a n <;> rfl
    | some byte =>
      by_cases good : byte < 256
      · simp only [guard,good,if_true,Option.pure_def,bind,Option.bind_some]
        cases gather m a n <;> cases gather m (a+n) k <;>
          simp [join,Nat.shiftLeft_eq,Nat.add_mul,Nat.mul_add,Nat.pow_add,Nat.add_assoc,
            Nat.mul_comm,Nat.mul_left_comm]
      · cases gather m a n <;> simp [guard,good,failure]

theorem splitLoad {m : Memory} {a n v : Nat} (got : gather m a (n*2) = some v) :
    gather m a n = some (cut v (n*8)) ∧
    gather m (a+n) n = some (v >>> (n*8)) ∧ (v >>> (n*8)) < 2^(n*8) := by
  rw [Nat.mul_two,adjacent] at got
  obtain ⟨lo,l,rest⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨hi,h,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  obtain ⟨left,right⟩ := halves _ hi _ (fits l)
  rw [left,right]
  exact ⟨l,h,fits h⟩

def width (p : Plan) := if p.pair then p.size*2 else p.size

/-- Partition the reference transfer into precisely the requested helper
calls. For the single-call pair keep its pair marker. -/
def packets (p : Plan) (combined : Bool) (t : Transfer) : List Packet :=
  if p.pair && !combined then
    [⟨t.store,t.address,p.size,false,cut t.value (p.size*8)⟩,
     ⟨t.store,t.address+p.size,p.size,false,t.value >>> (p.size*8)⟩]
  else [⟨t.store,t.address,t.bytes,combined,t.value⟩]

def applyCall (m : Memory) (p : Packet) : Memory :=
  if p.store then Trajectory.Flat.store m ⟨true,p.address,p.bytes,p.data,1⟩ else m

def install (m : Memory) (xs : List Packet) : Memory := xs.foldl applyCall m

theorem lowByte (v i n : Nat) (less : i < n) :
    octet (cut v (n*8)) i = octet v i := by
  have add : n*8 = 8*i + (n*8 - 8*i) := by omega
  have dvd : 256 ∣ 2^(n*8 - 8*i) := Nat.pow_dvd_pow 2 (show 8 ≤ n*8 - 8*i by omega)
  simp only [octet,trunc,Nat.shiftRight_eq_div_pow]
  rw [add,Nat.pow_add,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ dvd]

theorem highByte (v i n : Nat) :
    octet (v >>> (n*8)) i = octet v (n+i) := by
  simp only [octet,← Nat.shiftRight_add,Nat.mul_add,Nat.mul_comm n 8]

/-- Applying the two stores in program order has exactly the same effect
at every byte of the map as applying the single retail transfer. -/
theorem installed (m : Memory) (p : Plan) (combined : Bool) (t : Transfer)
    (size : t.bytes = width p) :
    install m (packets p combined t) =
      if t.store then Trajectory.Flat.store m t else m := by
  unfold packets
  split
  · rename_i pair
    have yes := (Bool.and_eq_true _ _).mp pair |>.1
    simp only [width,yes,if_true] at size
    cases st : t.store with
    | false => simp [install,applyCall]
    | true =>
      funext a
      simp only [install,List.foldl_cons,List.foldl_nil,applyCall,Trajectory.Flat.store,
        if_true,size]
      by_cases hi : t.address+p.size ≤ a ∧ a < t.address+p.size+p.size
      · rw [if_pos hi,if_pos (by omega),highByte]
        rw [show p.size+(a-(t.address+p.size)) = a-t.address by omega]
      · rw [if_neg hi]
        by_cases lo : t.address ≤ a ∧ a < t.address+p.size
        · rw [if_pos lo,if_pos (by omega),lowByte _ _ _ (by omega)]
        · rw [if_neg lo,if_neg (by omega)]
  · cases t.store <;> rfl

#print axioms halves
#print axioms fits
#print axioms adjacent
#print axioms splitLoad
#print axioms installed
end NiuePay.MemoryCalls
