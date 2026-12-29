function clause __DecodeA64_a(_, _) = throw (Error_Undefined())
function clause __DecodeA64_b(_, _) = throw (Error_Undefined())
function clause __DecodeA64_c(_, _) = throw (Error_Undefined())
function clause __DecodeA64_d(_, _) = throw (Error_Undefined())
function clause __DecodeA64_e(_, _) = throw (Error_Undefined())
function clause __DecodeA64_f(_, _) = throw (Error_Undefined())
function clause __DecodeA64_g(_, _) = throw (Error_Undefined())
function clause __DecodeA64_h(_, _) = throw (Error_Undefined())
function clause __DecodeA64_i(_, _) = throw (Error_Undefined())
function clause __DecodeA64_j(_, _) = throw (Error_Undefined())
function clause __DecodeA32_a(_, _) = throw (Error_Undefined())
function clause __DecodeA32_b(_, _) = throw (Error_Undefined())
function clause __DecodeA32_c(_, _) = throw (Error_Undefined())
function clause __DecodeA32_d(_, _) = throw (Error_Undefined())
function clause __DecodeA32_e(_, _) = throw (Error_Undefined())
function clause __DecodeA32_f(_, _) = throw (Error_Undefined())
function clause __DecodeA32_g(_, _) = throw (Error_Undefined())
function clause __DecodeT32(_, _) = throw (Error_Undefined())
function clause __DecodeT16(_, _) = throw (Error_Undefined())
end __DecodeA64_a
end __DecodeA64_b
end __DecodeA64_c
end __DecodeA64_d
end __DecodeA64_e
end __DecodeA64_f
end __DecodeA64_g
end __DecodeA64_h
end __DecodeA64_i
end __DecodeA64_j
end __DecodeA32_a
end __DecodeA32_b
end __DecodeA32_c
end __DecodeA32_d
end __DecodeA32_e
end __DecodeA32_f
end __DecodeA32_g
end __DecodeT32
end __DecodeT16
function clause __DecodeA64(pc, opcode) =
  match opcode {
  [_, bitone] @ 0b01 @ _ => __DecodeA64_a(pc, opcode),
  0x1 @ _ @ 0b0 @ (_ : bits(4)) => __DecodeA64_b(pc, opcode),
  0x2 @ _ => __DecodeA64_c(pc, opcode),
  0x3 @ _ => __DecodeA64_d(pc, opcode),
  0x4 @ _ => __DecodeA64_e(pc, opcode),
  0x5 @ _ => __DecodeA64_f(pc, opcode),
  0x6 @ _ => __DecodeA64_g(pc, opcode),
  0x7 @ _ => __DecodeA64_h(pc, opcode),
  0x8 @ _ => __DecodeA64_i(pc, opcode),
  0x9 @ _ => __DecodeA64_j(pc, opcode),
  }
end __DecodeA64
function clause __DecodeA32(pc, opcode) =
  match opcode {
  [_, bitone] @ 0b01 @ _ => __DecodeA32_a(pc, opcode),
  0x1 @ _ @ 0b0 @ (_ : bits(4)) => __DecodeA32_b(pc, opcode),
  0x2 @ _ => __DecodeA32_c(pc, opcode),
  0x3 @ _ => __DecodeA32_d(pc, opcode),
  0x4 @ _ => __DecodeA32_e(pc, opcode),
  0x5 @ _ => __DecodeA32_f(pc, opcode),
  0x6 @ _ => __DecodeA32_g(pc, opcode),
  }
end __DecodeA32
