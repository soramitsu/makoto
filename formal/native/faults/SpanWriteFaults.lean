import PrefixWriteFaults

namespace Norito.Native.Diagnostics.SpanWriteFaults
open PrefixWriteFaults

/-- X19 is loaded from the used field of the 65535-byte text object; X20 keeps the
    prefix writer's returned cursor over the linked byte-copy call. -/
def textCertificate (code : Array Nat) (base put copy dest : Nat) :=
  code.size == 64 && FieldWindows.matchRule code base (0,[
    0xd10143ff,0xa9034ff4,0xa9047bfd,0x910103fd,0x3dc00000,0x3d8007e0,0x52a00028,0xf8686873,
    0x2a0203e8,.cb 0xb4000008 24,0x52800029,0xf102027f,.cond 3 18,0xaa1303ea,0xd34efd4b,
    0xd347fd4a,0x91000529,.cb 0xb500000b 14,0xf9400fea,0xd350fe6b,0xf100017f,0xfa410140,
    .cond 2 30,.b 58,0x52800109,0xf9400fea,0xd350fe6b,0xf100017f,0xfa410140,.cond 3 58,
    0xcb01014a,0xeb090149,0xfa492262,.cond 8 58,0xaa0303f4,0x3dc00000,0x3d800be0,0xf100011f,
    0x1a9f07e2,0x910083e0,0xaa1303e3,.bl put,0xf2401c1f,.cond 0 58,0x529fffe8,0xa90023f4,
    0x910043e0,0x910003e2,0xaa0103f4,0xaa1303e3,.bl copy,0xab130281,.cond 2 dest,0x52800020,
    0xa9447bfd,0xa9434ff4,0x910143ff,0xd65f03c0,0xd2800000,0xd2800001,0xa9447bfd,
    0xa9434ff4,0x910143ff,0xd65f03c0])

def width (value : Word) (varint : Bool) :=
  if !varint then 8 else if value < 128 then 1 else count value.toNat+1

def widthReg (value : Word) (varint : Bool) : Word :=
  if !varint then 8 else if value < 128 then 1 else widthLoop value.toNat 1

theorem exactWidth (value : Word) (varint : Bool) :
    (widthReg value varint).toNat = width value varint := by
  unfold widthReg width
  split <;> try rfl
  split <;> try rfl
  rename_i multi
  have bound : count value.toNat+1 < 2^64 := by
    rw [count]; split
    · decide
    · rename_i c
      have mx := value.isLt
      have recur := count_le (value.toNat/128) (by omega)
      omega
  rw [widthCount,BitVec.toNat_add,BitVec.toNat_ofNat]
  change (1 + count value.toNat % 2^64) % 2^64 = count value.toNat+1
  omega

abbrev fits (pos len size width : Word) :=
  pos ≤ len ∧ width ≤ len-pos ∧ size ≤ len-pos-width

theorem fitsRoom {pos len size width : Word} (h : fits pos len size width) :
    pos.toNat+width.toNat+size.toNat ≤ len.toNat := by
  rcases h with ⟨p,w,s⟩
  change size.toNat ≤ (len-pos-width).toNat at s
  rw [BitVec.toNat_sub_of_le w,BitVec.toNat_sub_of_le p] at s
  change width.toNat ≤ (len-pos).toNat at w
  rw [BitVec.toNat_sub_of_le p] at w
  change pos.toNat ≤ len.toNat at p
  omega

theorem postPrefix {pos len size : Word} {varint : Bool} (h : fits pos len size (widthReg size varint)) :
    ∃ next, PrefixWriteFaults.dispatch pos len size varint = .ok next ∧ next.toNat+size.toNat ≤ len.toNat := by
  have room := fitsRoom h
  rw [exactWidth] at room
  let w := width size varint
  have short : w < 2^64 := by dsimp [w]; rw [←exactWidth]; exact BitVec.isLt _
  have lim := len.isLt
  have bound : pos.toNat+w < 2^64 := by omega
  have eq : (pos+BitVec.ofNat 64 w).toNat = pos.toNat+w := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt short,Nat.mod_eq_of_lt bound]
  refine ⟨pos+BitVec.ofNat 64 w,?_,by rw [eq]; exact room⟩
  rw [PrefixWriteFaults.dispatchSpec]
  change (if pos.toNat+w ≤ len.toNat then _ else _) = _
  rw [if_pos (by omega)]; rfl

/-- When the copy returns, the Darwin ABI preserves X19 and X20. All branches after
    the call use only these two saved values to select the final addition diagnostic. -/
def textCarry (pos len size : Word) (varint : Bool) :=
  if size.toNat / 65536 ≠ 0 ∨ ¬ fits pos len size (widthReg size varint) then false
  else match PrefixWriteFaults.dispatch pos len size varint with
    | .ok next => decide (2^64 ≤ next.toNat+size.toNat)
    | _ => false

theorem noTextCarry (pos len size : Word) (varint : Bool) : textCarry pos len size varint = false := by
  unfold textCarry
  split
  · rfl
  · rename_i h
    have fit := (not_or.mp h).2
    obtain ⟨next,ret,bound⟩ := postPrefix (Classical.byContradiction fit)
    rw [ret]
    have hi := len.isLt
    simp only [decide_eq_false_iff_not]
    omega

/-- Every ordinary put_span word. The memcpy and memmove arms save the cursor in X21.
    The 64-byte copy prefix and the following scalar loop preserve X1 and X19, the
    cursor and byte count consumed by the final ADDS. -/
def spanCertificate (code : Array Nat) (base put memcpy memmove copyFault prefixCarry endCarry : Nat) :=
  code.size == 123 && FieldWindows.matchRule code base (0,[
    0xd10103ff,0xa90157f6,0xa9024ff4,0xa9037bfd,0x9100c3fd,0x3dc00000,0x3d8003e0,0xf9400473,
    .cb 0x34000002 22,0x52800028,0xf102027f,.cond 3 17,0xaa1303e9,0xd34efd2a,0xd347fd29,0x91000508,
    .cb 0xb500000a 13,0xf94007f5,0xeb0102a9,0xfa492102,.cond 9 27,.b 60,0x52800108,0xf94007f5,
    0xeb0102a9,0xfa492102,.cond 8 60,0xab010108,.cond 2 prefixCarry,0xeb0802a8,0xfa482262,.cond 8 60,
    0xf9400074,0x910003e0,0xaa1303e3,.bl put,0xf2401c1f,.cond 0 60,0xf94003e8,0xeb0102a9,
    .cb 0xb4000013 67,.cond 3 67,0xeb09027f,.cond 8 67,0x8b010100,0xeb14001f,.cond 0 115,0xcb000289,
    0xeb14000a,0x9a898149,0xeb13013f,.cond 2 81,0xeb14001f,.cond 8 68,0xaa0103f5,0xaa1403e1,
    0xaa1303e2,.bl memmove,0xaa1503e1,.b 115,0xd2800000,0xd2800001,0xa9437bfd,0xa9424ff4,
    0xa94157f6,0x910103ff,0xd65f03c0,.cb 0xb4000013 115,0xeb0102a9,0x9a8933e9,0xd100066a,0xeb09015f,
    0x9a893149,0xf101013f,.cond 3 79,0x8b08002b,0xcb14016a,0xf101015f,.cond 2 87,0xd2800009,
    .b 101,0xaa0103f5,0xaa1403e1,0xaa1303e2,.bl memcpy,0xaa1503e1,.b 115,0x91000529,
    0xf240152a,0x5280080c,0x9a8a018a,0xcb0a0129,0x9100828a,0x9100816b,0xaa0903ec,0xad7f0540,
    0xacc20d42,0xad3f0560,0xac820d62,0xf101018c,.cond 1 95,0x8b09002a,0x8b0a0108,0xeb15003f,
    0x9a95302a,0x8b0a012a,0xcb15014a,0xcb09026b,0x8b090289,.cb 0xb400000a copyFault,0x3840152c,0x3800150c,
    0x9100054a,0xf100056b,.cond 1 109,0xab130021,.cond 2 endCarry,0x52800020,0xa9437bfd,0xa9424ff4,
    0xa94157f6,0x910103ff,0xd65f03c0])

inductive Fault | headCarry | copyBounds | tailCarry deriving DecidableEq

def spanFault (pos len size : Word) (varint fast vector : Bool) : Option Fault :=
  let w := widthReg size varint
  if len < pos ∨ len-pos < w then none
  else if 2^64 ≤ w.toNat+pos.toNat then some .headCarry
  else if len < w+pos ∨ len-(w+pos) < size then none
  else match PrefixWriteFaults.dispatch pos len size varint with
    | .ok next =>
      if (copySelection fast vector next.toNat len.toNat size.toNat size.toNat).isSome then some .copyBounds
      else if 2^64 ≤ next.toNat+size.toNat then some .tailCarry else none
    | _ => none

theorem noSpanFault (pos len size : Word) (varint fast vector : Bool) : spanFault pos len size varint fast vector = none := by
  unfold spanFault
  dsimp only
  split
  · rfl
  · rename_i h
    have order : pos ≤ len := Nat.le_of_not_lt (not_or.mp h).1
    have widthFit : widthReg size varint ≤ len-pos := Nat.le_of_not_lt (not_or.mp h).2
    have subNat := BitVec.toNat_sub_of_le order
    have cap : (widthReg size varint).toNat ≤ (len-pos).toNat := widthFit
    have cmp : pos.toNat ≤ len.toNat := order
    have lim := len.isLt
    have noCarry : (widthReg size varint).toNat+pos.toNat < 2^64 := by omega
    rw [if_neg (Nat.not_le_of_lt noCarry)]
    split
    · rfl
    · rename_i tail
      have save : widthReg size varint + pos ≤ len := Nat.le_of_not_lt (not_or.mp tail).1
      have sizeFit : size ≤ len-(widthReg size varint+pos) := Nat.le_of_not_lt (not_or.mp tail).2
      have diff : len-(widthReg size varint+pos) = len-pos-widthReg size varint := by
        rw [BitVec.sub_sub,BitVec.add_comm pos]
      rw [diff] at sizeFit
      obtain ⟨next,ret,room⟩ := postPrefix (varint:=varint) ⟨order,widthFit,sizeFit⟩
      rw [ret]
      simp only [copyBytesSelection,if_pos (show size.toNat ≤ len.toNat - next.toNat by omega),
                 Option.isSome_none, Bool.false_eq_true,if_false]
      rw [if_neg (by omega)]

end Norito.Native.Diagnostics.SpanWriteFaults
