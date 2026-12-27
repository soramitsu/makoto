∀ (regs : Nat → BitVec 64) (slide : BitVec 64) (mem : BitVec 64 → BitVec 64),
  let sx := fun (n bits : Nat) => if n < 2^(bits-1) then (n : Int) else (n : Int) - (2^bits : Nat)
  let put := fun (r : Nat → BitVec 64) (d : Nat) (v : BitVec 64) (i : Nat) => if i = d then v else r i
  let r0 := regs
  @STEPS@
  let call : Nat := @CALL@
  let abort : Int := @FAIL@ + 4*sx (call%2^26) 26
  (@VALID@(call >>> 26 == 37)) = true ∧
  (if equal then (@NEXT@ : Int) else branch) =
   (if mem (mem (slide + @SLOT@)) = mem (regs 29 + @SPILL@) then @NEXT@ else @FAIL@) ∧
  abort = @TERMINAL@
