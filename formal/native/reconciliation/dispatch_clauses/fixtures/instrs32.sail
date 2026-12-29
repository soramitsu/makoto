

function clause __DecodeT16 ((pc, (0b1010011011000000 as __opcode)) if SEE < 1) = {
    SEE = 1;
    let x = Slice(__opcode, 2, 1);
    let y = Slice(__opcode, 6, 2);
    if (([__opcode[7]] != 0b1 | [__opcode[3]] != 0b0) | [__opcode[5]] != 0b0) | [__opcode[4]] != 0b1 then {
        throw(Error_ConstrainedUnpredictable())
    } else {
        decode_zzz(y, x)
    }
}
