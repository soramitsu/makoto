function ALUExceptionReturn address = {
    if PSTATE.EL == EL2 then {
        throw(Error_Undefined())
    } else if PSTATE.M == M32_User | PSTATE.M == M32_System then {
        let c : Constraint = ConstrainUnpredictable(Unpredictable_ALUEXCEPTIONRETURN);
        assert(c == Constraint_UNDEF | c == Constraint_NOP);
        match c {
          Constraint_UNDEF => {
              throw(Error_Undefined())
          },
          Constraint_NOP => {
              EndOfInstruction()
          },
          _ => ()
        }
    } else {
        AArch32_ExceptionReturn(address, SPSR_read(32))
    }
}
