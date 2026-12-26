import DataGuarded
import OctetResult

/-! Regenerate all three obligations of the actual reader. At EOF and
    the largest byte the library call has a constant argument. The other
    path uses the failed comparison to justify the checked addition. -/
namespace Makoto.S1.Raw.Full.Goal.Cert.Octet
open Schema Package
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 65536

def reader : Func := (program.fns[6]?).getD boundary

theorem callsChecked : Calls.accepts handed program = true := by cbv
theorem acyclic : layered program = true := by cbv

theorem reads :
    Package.function (Guarded.replay Steps.checker) program reader [none,none,none] = true := by
  cbv

#print axioms callsChecked
#print axioms acyclic
#print axioms reads
end Makoto.S1.Raw.Full.Goal.Cert.Octet
