import TextCopy

set_option maxHeartbeats 4000000

theorem complete_space (pos width n limit : Nat) :
    (pos ≤ limit ∧ width ≤ limit-pos ∧ n ≤ limit-(pos+width)) ↔
      pos+width+n ≤ limit := by omega

theorem destinations (base pos width n limit src : Nat)
    (positive : 0<n) (space : pos+width+n ≤ limit)
    (bounds : base+limit < 2^64 ∧ src+n < 2^64)
    (loans : src+n ≤ base ∨ base+limit ≤ src) :
    let d := base+pos+width
    d ≠ src ∧ n ≤ (if src<d then d-src else src-d) ∧ pos+width+n<2^64 := by
  dsimp; split <;> omega

theorem memory_effect (m : Nat → UInt8) (src base pos width n limit : Nat)
    (space : pos+width+n ≤ limit) (loans : src+n ≤ base ∨ base+limit ≤ src) :
    Makoto.NativeLoops.Suffix.copy m src (base+pos+width) n =
      Makoto.NativeLoops.Suffix.move m src (base+pos+width) n := by
  apply Norito.Native.TextCopy.scalar_eq_memcpy
  omega

-- The record encodes success, span delegation, UTF-8 validation and tag write.
-- The lifter checks their order, the two slice descriptors and all effect
-- destinations before adding a row. The three encoder-visible Writer fields
-- are checked symbolically in each applicable row.
def spec (k : Nat) (tag room empty ok utf failed : Bool) : Nat :=
  let readString := k==3
  let writeString := k==2 || k==11
  let tagged := 4≤k && k≤8
  let absent := (k==5 || k==7) && !tag
  let run := k<7 || !failed
  let delegate := run && (!tagged || room) && !absent && (!writeString || utf)
  let accepted := if readString then ok && utf else
    (delegate && ok) || (absent && run && empty && room)
  accepted.toNat + 2*delegate.toNat + 4*((writeString && run) || (readString && ok)).toNat +
    8*(tagged && accepted).toNat
