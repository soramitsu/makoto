function MemAtomic (addr, op) = {
  oldvalue = PhysMemRead(addr);
  oldvalue = BigEndianReverse(oldvalue);
  match accdesc.modop {
    MemAtomicOp_ADD => { newvalue = oldvalue + operand },
    MemAtomicOp_BIC => { newvalue = oldvalue & not_vec(operand) },
    MemAtomicOp_EOR => { newvalue = EOR(oldvalue, operand) },
    MemAtomicOp_ORR => { newvalue = oldvalue | operand },
    MemAtomicOp_SMAX => { newvalue = Max(SInt(oldvalue), SInt(operand))['size - 1 .. 0] },
    MemAtomicOp_SMIN => { newvalue = Min(SInt(oldvalue), SInt(operand))['size - 1 .. 0] },
    MemAtomicOp_UMAX => { newvalue = Max(UInt(oldvalue), UInt(operand))['size - 1 .. 0] },
    MemAtomicOp_UMIN => { newvalue = Min(UInt(oldvalue), UInt(operand))['size - 1 .. 0] },
    MemAtomicOp_SWP => { newvalue = operand },
    MemAtomicOp_CAS => { newvalue = operand; cmpfail = cmpoperand != oldvalue },
    MemAtomicOp_GCSSS1 => { newvalue = operand; cmpfail = cmpoperand != oldvalue },
  }
  if not_bool(cmpfail) then {
    PhysMemWrite(addr, BigEndianReverse(newvalue));
  }
  return(oldvalue)
}
