import OpenWindows

namespace Norito.Native.Diagnostics.SpanReadFaults

/-- The 43 ordinary ARM64 words of get_span. The callee writes its tag, value and next
    cursor into an unaliased 24-byte result at SP+8. X20 preserves the caller's ABI end. -/
def certificate (code : Array Nat) (base helper subFault addFault : Nat) :=
  code.size == 43 && FieldWindows.matchRule code base (0,[
    0xd10143ff,0xa9034ff4,0xa9047bfd,0x910103fd,0xaa0203f4,0xaa0803f3,0x3dc00000,0x3d800be0,
    0x910023e8,0x910083e0,.bl helper,0x394023e8,.cb 0x34000008 25,
    0xf9400fe8,0xeb08028a,.cond 3 subFault,0xf9400be9,0xeb0a013f,.cond 9 29,
    0xa9007e7f,0xf9000a7f,0xa9447bfd,0xa9434ff4,0x910143ff,0xd65f03c0,
    0x5280000a,0xd2800008,0xd2800009,.b 32,0xab090109,.cond 2 addFault,0x5280002a,
    0xb800b3ff,0xb9000bff,0x3900026a,0xb800127f,0xb840b3ea,0xb900066a,0xa900a668,
    0xa9447bfd,0xa9434ff4,0x910143ff,0xd65f03c0])

inductive Exit | returned | subFault | addFault deriving DecidableEq

/-- The caller's boolean is passed directly to get_prefix. Abstracting its decoded word
    by an arbitrary 64-bit value covers every possible payload size in the returned slot. -/
def dispatch (act input) (cursor stop len : Word) (varint : Bool) (value : Word) :=
  match OpenWindows.result act input cursor stop len (if varint then 2 else 0) with
  | none => Exit.returned
  | some next =>
    if stop.toNat < next then Exit.subFault
    else if (stop - BitVec.ofNat 64 next) < value then Exit.returned
    else if 2^64 ≤ next + value.toNat then Exit.addFault
    else Exit.returned

theorem returns (act input cursor stop len varint value) :
    dispatch act input cursor stop len varint value = .returned := by
  unfold dispatch
  split
  · rfl
  · rename_i next ok
    have bound := OpenWindows.bounded ok
    rw [if_neg (by omega)]
    split
    · rfl
    · rename_i fits
      have limit := stop.isLt
      have nextLt : next < 2^64 := by omega
      have conv : (BitVec.ofNat 64 next).toNat = next := by simp [BitVec.toNat_ofNat,Nat.mod_eq_of_lt nextLt]
      have nb : BitVec.ofNat 64 next ≤ stop := by change (BitVec.ofNat 64 next).toNat ≤ stop.toNat; rwa [conv]
      change ¬ (stop - BitVec.ofNat 64 next).toNat < value.toNat at fits
      rw [BitVec.toNat_sub_of_le nb,conv] at fits
      rw [if_neg (by omega)]

end Norito.Native.Diagnostics.SpanReadFaults
