import ConcreteVector

/-! Packed registers at the generated vector subrange interface. -/
namespace NiuePay.ConcreteVectorBits
open NiuePay.ConcreteVector
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {w : Nat} {σ : Type}

/-- The unsigned subrange length uses a modular subtraction at offset zero. -/
def length64 (hi lo : Nat) : Nat :=
  (BitVec.ofNat 64 hi - (BitVec.ofNat 64 lo - 1)).toNat

theorem subrange (lo w : Nat) (positive : w > 0) (fits : lo+w ≤ 128) :
    length64 (lo+w-1) lo = w := by
  unfold length64
  rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [show (1 : BitVec 64).toNat = 1 by decide]
  omega

def lane (w : Nat) (v : BitVec 128) (i : Nat) : BitVec w :=
  (v >>> (i*w)).setWidth w

theorem read (v : BitVec 128) (w i : Nat) :
    lane w v i = v.extractLsb' (i*w) w := by
  apply BitVec.eq_of_getLsbD_eq
  intro j _
  rw [lane,BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_extractLsb']

def writeBit (dst : BitVec 128) (i : Nat) (v : Bool) : BitVec 128 :=
  if v then dst ||| (1#128 <<< i) else dst &&& ~~~(1#128 <<< i)

theorem bit (dst : BitVec 128) (i : Nat) (v : Bool) (j : Nat) (fit : j < 128) :
    (writeBit dst i v).getLsbD j = if j = i then v else dst.getLsbD j := by
  have mask : (1#128 <<< i).getLsbD j = decide (j = i) := by
    rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]
    by_cases h : j < i
    · simp [h,Nat.ne_of_lt h]
    · by_cases heq : j = i
      · subst j
        simp [fit]
      · simp [h,heq,show j-i ≠ 0 by omega]
  cases v <;> by_cases heq : j = i <;>
    simp only [writeBit,Bool.false_eq_true,if_false,if_true,BitVec.getLsbD_or,
      BitVec.getLsbD_and,BitVec.getLsbD_not,mask] <;> simp [heq,fit]

/-- A single GMP test and set or clear on each iteration, in ascending order. -/
def copy (dst : BitVec 128) (v : BitVec w) (lo : Nat) : Nat → BitVec 128
  | 0 => dst
  | n+1 => writeBit (copy dst v lo n) (lo+n) (v.getLsbD n)

theorem copied (dst : BitVec 128) (v : BitVec w) (lo n j : Nat) (fit : j < 128) :
    (copy dst v lo n).getLsbD j =
      if lo ≤ j ∧ j < lo+n then v.getLsbD (j-lo) else dst.getLsbD j := by
  induction n with
  | zero => rw [copy,if_neg (by omega)]
  | succ n ih =>
    rw [copy,bit _ _ _ _ fit,ih]
    split
    · next h => rw [if_pos (by omega),show j-lo = n by omega]
    · split
      · rw [if_pos (by omega)]
      · rw [if_neg (by omega)]

def write (dst : BitVec 128) (i : Nat) (v : BitVec w) : BitVec 128 :=
  copy dst v (i*w) (length64 ((i+1)*w-1) (i*w))

theorem updated (dst : BitVec 128) (i : Nat) (v : BitVec w)
    (positive : 0 < w) (fits : (i+1)*w ≤ 128) :
    lane w (write dst i v) = put (lane w dst) i v := by
  rw [Nat.succ_mul] at fits
  rw [write,Nat.succ_mul,subrange _ _ positive fits]
  funext j
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  by_cases eq : j = i
  · subst j
    rw [put,if_pos rfl,lane,BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight,
        copied _ _ _ _ _ (by omega),if_pos (by omega),Nat.add_sub_cancel_left]
    simp [hk]
  · rw [put,if_neg eq,lane,lane,BitVec.getLsbD_setWidth,BitVec.getLsbD_setWidth,
        BitVec.getLsbD_ushiftRight,BitVec.getLsbD_ushiftRight]
    by_cases limit : j*w+k < 128
    · rw [copied _ _ _ _ _ limit, if_neg]
      rcases Nat.lt_or_gt_of_ne eq with h|h
      · have le := Nat.mul_le_mul_right w h
        rw [Nat.succ_mul] at le
        omega
      · have le := Nat.mul_le_mul_right w h
        rw [Nat.succ_mul] at le
        omega
    · rw [BitVec.getLsbD_of_ge _ _ (by omega),BitVec.getLsbD_of_ge _ _ (by omega)]


def input {d : Nat} (w : Nat) (x : BitVec d) (i : Nat) : BitVec w :=
  (x >>> (i*w)).setWidth w

theorem truncated (w d i : Nat) (v : BitVec 128) (fit : (i+1)*w ≤ d) :
    input w (v.setWidth d) i = lane w v i := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [Nat.succ_mul] at fit
  rw [lane,input,BitVec.getLsbD_setWidth,BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_setWidth]
  simp [show i*w+j < d by omega]

abbrev Response (σ : Type) := σ × Option (BitVec 128)

def view (w : Nat) (r : Response σ) : Result w σ :=
  ⟨r.1,r.2.map (lane w)⟩

def packed {d : Nat} (op : Convert w σ) (source : BitVec d) (last : Int) :
    Nat → Nat → BitVec 128 → σ → Option (Response σ)
  | 0,_,_,_ => none
  | fuel+1,i,r,s =>
    if (i:Int) > last then some (s,some r) else
    let (s',v) := op (input w source i) s
    match v with
    | none => some (s',none)
    | some y => packed op source last fuel (i+1) (write r i y) s'

theorem representation (op : Convert w σ) (src dst : BitVec 128) (s : σ)
    (d i count : Nat) (positive : w > 0)
    (bound : (i+count)*w ≤ d) (fits : d ≤ 128) :
    let last : Int := (i:Int)+count-1
    (packed op (src.setWidth d) last (count+1) i dst s).map (view w) =
    loop op (lane w src) last (count+1) i (lane w dst) s := by
  dsimp only
  induction count generalizing i dst s with
  | zero =>
    rw [loop,packed,if_pos (by omega),if_pos (by omega)]
    rfl
  | succ n ih =>
    have good := Nat.le_trans (Nat.mul_le_mul_right w (show i+1 ≤ i+n.succ by omega)) bound
    rw [loop,packed,if_neg (by omega),if_neg (by omega),truncated _ _ _ _ good]
    cases h : op (lane w src i) s with
    | mk st val =>
      cases val with
      | none => rfl
      | some y =>
        have step := ih (write dst i y) st (i+1) (by rw [show i+1+n = i+n.succ by omega]; exact bound)
        rw [updated dst _ _ positive (by omega)] at step
        rw [show (i:Int)+(n+1:Nat)-1 = ↑(i+1:Nat)+(n:Int)-1 by omega]
        exact step

def initial (n : Nat) (merge : Bool) (prior : BitVec 128) : BitVec 128 :=
  if n = 1 ∧ merge then prior else 0

theorem zero (w : Nat) : lane w 0 = fun _ => 0 := by
  funext i
  apply BitVec.eq_of_getLsbD_eq
  intro j _
  rw [lane,BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight]
  simp

theorem initialView (w n : Nat) (merge : Bool) (prior : BitVec 128) :
    lane w (initial n merge prior) = start n merge (lane w prior) := by
  unfold initial start
  split
  · rfl
  · exact zero w

/-- The initial source and destination are allowed to coincide. All state
    transitions inside the element primitive, including failure, are preserved. -/
theorem packedAgreement (op : Convert w σ) (src prior : BitVec 128) (s : σ)
    (n : Nat) (merge : Bool) (positive : w > 0) (fits : n*w ≤ 128) :
    (packed op (src.setWidth (n*w)) ((n:Int)-1) (n+1) 0
      (initial n merge prior) s).map (view w) =
    some (foreachLane op (lane w src) (List.range' 0 n)
      (start n merge (lane w prior)) s) := by
  have h := representation op src (initial n merge prior) s (n*w) 0 n positive (by simp) fits
  rw [← agreement]
  simpa [initialView] using h

theorem injective (positive : 0 < w) (x y : BitVec 128)
    (h : lane w x = lane w y) : x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  have k := congrArg (fun f : Reg w => (f (i/w)).getLsbD (i%w)) h
  have rem := Nat.mod_lt i positive
  have ix : i/w*w+i%w = i := by rw [Nat.mul_comm,Nat.div_add_mod]
  simp only [lane,BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight,ix,
    decide_eq_true rem,Bool.true_and] at k
  exact k

/-- Recover the actual packed register after normal execution, even
    when the source and destination are the same register. -/
theorem normal (op : Convert w σ) (f : BitVec w → BitVec w)
    (returns : ∀ x st, (op x st).2 = some (f x))
    (src prior : BitVec 128) (s : σ) (n : Nat) (merge : Bool)
    (positive : w > 0) (fits : n*w ≤ 128) :
    ∃ s' out, packed op (src.setWidth (n*w)) ((n:Int)-1) (n+1) 0
      (initial n merge prior) s = some (s',some out) ∧
      ∀ j, lane w out j = if j < n then f (lane w src j)
        else if n = 1 ∧ merge then lane w prior j else 0 := by
  have h := packedAgreement op src prior s n merge positive fits
  obtain ⟨r,ok⟩ := successful op f returns (lane w src)
    (start n merge (lane w prior)) s (List.range' 0 n)
  generalize packed op (src.setWidth (n*w)) ((n:Int)-1) (n+1) 0
    (initial n merge prior) s = result at *
  cases result with
  | none => contradiction
  | some response =>
    obtain ⟨s',x⟩ := response
    have output := congrArg Result.output (Option.some.inj h)
    cases x with
    | none =>
      rw [ok] at output
      contradiction
    | some out =>
      refine ⟨s',out,rfl,?_⟩
      intro j
      split
      · next lt => exact active op f returns _ _ s 0 n j (by omega) _ output.symm
      · next ge => exact inactive op (lane w src) (lane w prior) s n j merge (by omega) (lane w out) output.symm

/-- No participant may read past either the truncated source or the result. -/
theorem bounds (w n i : Nat) (positive : 0 < w) (fits : n*w ≤ 128) (live : i < n) :
    i*w+w ≤ n*w ∧ (i+1)*w ≤ 128 ∧
    length64 (i*w+w-1) (i*w) = w ∧ length64 ((i+1)*w-1) (i*w) = w := by
  have le := Nat.mul_le_mul_right w live
  rw [Nat.succ_mul] at le
  rw [Nat.succ_mul,subrange _ _ positive (by omega)]
  omega

#print axioms subrange
#print axioms read
#print axioms bit
#print axioms copied
#print axioms updated
#print axioms truncated
#print axioms representation
#print axioms zero
#print axioms initialView
#print axioms packedAgreement
#print axioms injective
#print axioms normal
#print axioms bounds
end NiuePay.ConcreteVectorBits
