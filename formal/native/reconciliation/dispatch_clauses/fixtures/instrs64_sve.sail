function clause __DecodeA64_c ((pc, ([bitone, _, bitzero, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] as __opcode)) if Slice(__opcode, 28, 4) != 0b1111 & SEE < 3) = {
    SEE = 3;
    let b = Slice(__opcode, 4, 5);
    decode_negative(b)
}
