function clause __DecodeA64_b ((pc, ([bitone, _, bitzero, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if not_bool((match Slice(__opcode, 0, 5) {
  [bitone, bitone, _, _, _] => true,
  _ => false
}) : bool) & SEE < 2) = {
    SEE = 2;
    decode_special()
}
