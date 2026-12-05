import FieldWindows

namespace Norito.Native.Diagnostics.FrameCopyFaults
open FieldWindows

structure Targets where
  base : Nat
  header : Nat
  word : Nat
  crc : Nat
  copy : Nat
  move : Nat

/-- The 166 ordinary words end immediately before the three linked diagnostic blocks.
    X19 holds the input count, X20 the header size, X22 the output capacity, and X23 the input length.
    These four registers survive every returning call under the Darwin ABI. -/
def certificate (body : Array Nat) (t : Targets) := body.size==166 && ([
  (0,[
    0xd10183ff,0xa9025ff8,0xa90357f6,0xa9044ff4,0xa9057bfd,0x910143fd,
    0xaa0503f3,0x3dc00001,0x3dc00020,0xad0007e0,0x2a0203e2,0xd1000468]),
  (12,[
    0xca080069,0xeb08013f,.cond 9 35,0x52800508,0x52800609,0x5280080a,
    0xf100807f,0x9a83014a,0xf100407f,0x9a8a0129,0xf100247f,0x9a893109,
    0xf100085f,0x9a890114]),
  (26,[
    0xf9400ff6,0xeb16029f,0x1a9f87e8,0xd2800000,0x52a08009,0xeb09027f,
    .cond 9 42,0xaa0003e1,.b 61]),
  (35,[
    0xd2800014,0x52800008,0xf9400ff6,0xd2800000,0x52a08009,0xeb09027f,
    .cond 8 33]),
  (42,[
    .cb 0x34000008 108,0xf9400497,0xf94007e8,0xf100411f,0xfa570262,0xaa0003e1,
    .cond 8 61]),
  (49,[
    0xeb1402c8,.cond 3 176]),
  (51,[
    0xeb08027f,.cond 9 67,0xd2800000,0xd2800001,0xa9457bfd,0xa9444ff4,
    0xa94357f6,0xa9425ff8,0x910183ff,0xd65f03c0,0xa9457bfd,0xa9444ff4,
    0xa94357f6,0xa9425ff8,0x910183ff,0xd65f03c0]),
  (67,[
    0xf9400095,0x910043e0,0x910003e1,0xaa1403e3,0xaa1303e4,.bl t.header,
    0xd1000669,0xeb17013f,.cond 2 94,0xf9400be8]),
  (77,[
    0x8b140100,.cb 0xb4000015 85,.cb 0xb4000008 85,0xcb0002a8,0xeb15000a,0x9a888148,
    0xeb13011f,.cond 2 146,0xeb15001f,.cond 0 145,0xcb0002a8,0xeb15000a,
    0x9a888148,0xeb13011f,.cond 2 117,0xeb15001f,.cond 9 162]),
  (94,[
    .cb 0xb4000013 115,0xf9400be8,0xeb1402ca,0x9a8a33ea,0xeb09015f,0x9a893149,
    0xf101013f,.cond 3 106,0x8b08028b,0xcb15016a,0xf101015f,.cond 2 121]),
  (106,[
    0xd2800009,.b 135,0xaa0003e1,0xa9457bfd,0xa9444ff4,0xa94357f6,
    0xa9425ff8,0x910183ff,0xd65f03c0,0xd2800002,.b 150]),
  (117,[
    0xaa1503e1,0xaa1303e2,.bl t.copy,.b 145]),
  (121,[
    0x91000529,0xf240152a,0x5280080c,0x9a8a018a,0xcb0a0129,0x910082aa,
    0x9100816b,0xaa0903ec,0xad7f0540,0xacc20d42,0xad3f0560,0xac820d62,
    0xf101018c,.cond 1 129]),
  (135,[
    0x8b0902aa,0x8b14012b,0xcb090269,0xeb16017f,.cond 2 166,0x3840154c,
    0x382b690c,0x9100056b,0xf1000529,.cond 1 138]),
  (145,[
    0xd2800000,0xaa1503e1,0xaa1303e2,.bl t.crc,0xaa0003e2]),
  (150,[
    0x910043e0,0x528003e1,.bl t.word,0xab130281,.cond 2 186,0x52800020,
    0xa9457bfd,0xa9444ff4,0xa94357f6,0xa9425ff8,0x910183ff]),
  (161,[
    0xd65f03c0,0xaa1503e1,0xaa1303e2,.bl t.move,.b 145])
  ] : List (Nat × Code)).all (matchRule body t.base)

def offset (layout align : Word) : Word :=
  if layout.setWidth 32=2 ∨ align<9 then 40 else if align=16 then 48 else if align=32 then 64 else align

/-- With X9 := min(remaining capacity, count-1), the vector route executes an integral
    number of 64-byte iterations and leaves at least one byte for the checked scalar loop. -/
def vectorBytes (cap start n : Word) (vector : Bool) : Word :=
  let room := if cap<start then 0 else cap-start
  let m := if room<n-1 then room else n-1
  if vector && decide (64≤m) then
    let k := m+1
    let rem := k &&& 63
    k - (if rem=0 then 64 else rem)
  else 0

theorem prefixLess (cap start n : Word) (vector : Bool) (pos : n≠0) : (vectorBytes cap start n vector).toNat<n.toNat := by
  let room := if cap<start then 0 else cap-start
  let m := if room<n-1 then room else n-1
  let k := m+1
  change (if vector && decide (64≤m) then k-(if k &&& 63=0 then 64 else k &&& 63) else 0).toNat<n.toNat
  by_cases yes : (vector && decide (64≤m)) = true
  · rw [if_pos yes]
    have enabled := Bool.and_eq_true_iff.mp yes
    have wide : 64≤m := of_decide_eq_true enabled.2
    have less : m≤n-1 := by dsimp only [m]; split <;> bv_omega
    have npos : 0<n.toNat := by bv_omega
    have dec : (n-1).toNat=n.toNat-1 := BitVec.toNat_sub_of_le (by bv_omega)
    change m.toNat≤(n-1).toNat at less
    rw [dec] at less
    have one : (1:Word).toNat=1 := rfl
    have hi := n.isLt
    have fit : (m+1).toNat=m.toNat+1 := Nat.mod_eq_of_lt (by omega)
    have rem : (k &&& 63).toNat=k.toNat%64 := Nat.and_two_pow_sub_one_eq_mod _ 6
    change (k-(if k &&& 63=0 then 64 else k &&& 63)).toNat<n.toNat
    change 64≤m.toNat at wide
    change k.toNat=m.toNat+1 at fit
    split
    · rw [BitVec.toNat_sub_of_le (show (64:Word)≤k by change 64≤k.toNat; omega)]
      change k.toNat-64<n.toNat; omega
    · rename_i nonzero
      have v : 0<(k &&& 63).toNat := by bv_omega
      have le : k &&& 63≤k := by change _≤k.toNat; rw [rem]; exact Nat.mod_le ..
      rw [BitVec.toNat_sub_of_le le]
      omega
  · rw [if_neg yes];change 0<n.toNat; bv_omega

/-- A true result records a fault reached within the supplied number of scalar iterations. -/
def scalar (cap i remaining : Word) : Nat → Bool
  | 0 => false
  | fuel+1 => if i≥cap then true else if remaining-1=0 then false else scalar cap (i+1) (remaining-1) fuel

theorem scalarSafe (cap : Word) (fuel : Nat) (i remaining : Word) (positive : 0<remaining.toNat)
    (room : i.toNat+remaining.toNat≤cap.toNat) : scalar cap i remaining fuel=false := by
  induction fuel generalizing i remaining with
  | zero => rfl
  | succ fuel ih =>
    rw [scalar,if_neg (show ¬i≥cap by change ¬i.toNat≥cap.toNat;omega)]
    split
    · rfl
    · rename_i again
      have one : (1:Word).toNat=1 := rfl
      have h := cap.isLt
      have step : (i+1).toNat=i.toNat+1 := Nat.mod_eq_of_lt (by omega)
      have rest : (remaining-1).toNat=remaining.toNat-1 := BitVec.toNat_sub_of_le (by bv_omega)
      apply ih
      · bv_omega
      · omega

inductive Fault | output | subtract | addition deriving DecidableEq

/-- The copy strategy and alias comparisons can select either fast route or either scalar entry.
    Each possible finite path has the same absence of local faults. -/
def select (layout align cap sch src n : Word) (fast vector : Bool) (fuel : Nat) : Option Fault :=
  let start := offset layout align
  let admitted := (align ^^^ (align-1)) > (align-1) ∧ start≤cap
  if n>67108864 ∨ ¬admitted then none
  else if sch≠16 ∨ n>src then none
  else if cap<start then some .subtract
  else if n>cap-start then none
  else
    let k := vectorBytes cap start n vector
    let scalarRoute := n≠0 ∧ (!fast || (n-1)≥src)
    if scalarRoute ∧ scalar cap (start+k) (n-k) fuel then some .output
    else if 2^64≤start.toNat+n.toNat then some .addition else none

theorem fromEntry (layout align cap sch src n : Word) (fast vector : Bool) (fuel : Nat) :
    select layout align cap sch src n fast vector fuel = none := by
  unfold select
  dsimp only
  split
  · rfl
  · rename_i accepted
    have available : offset layout align ≤ cap := by
      by_cases room : offset layout align ≤ cap
      · exact room
      · exact (accepted (Or.inr (fun bound => room bound.2))).elim
    let start := offset layout align
    change start≤cap at available
    split
    · rfl
    · rw [if_neg (show ¬cap<start by exact Nat.not_lt_of_ge available)]
      split
      · rfl
      · rename_i fits
        have enough : n.toNat ≤ (cap-start).toNat := Nat.le_of_not_lt fits
        rw [BitVec.toNat_sub_of_le available] at enough
        have room : start.toNat+n.toNat≤cap.toNat := by
          change start.toNat≤cap.toNat at available;omega
        have h := cap.isLt
        have below : ¬2^64≤start.toNat+n.toNat := by omega
        rw [if_neg below]
        apply if_neg
        rintro ⟨⟨positive,_⟩,hit⟩
        let k := vectorBytes cap start n vector
        have lo : k.toNat<n.toNat := prefixLess cap start n vector positive
        have add : (start+k).toNat=start.toNat+k.toNat := Nat.mod_eq_of_lt (by omega)
        have rest : (n-k).toNat=n.toNat-k.toNat := BitVec.toNat_sub_of_le (Nat.le_of_lt lo)
        have ok := scalarSafe cap fuel (start+k) (n-k) (by omega) (by omega)
        exact Bool.noConfusion (ok.symm.trans hit)

end Norito.Native.Diagnostics.FrameCopyFaults
