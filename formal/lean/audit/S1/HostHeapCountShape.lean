import HostHeapCountAllocate
import HostHeapCountDecrease

/-! The dynamic shape test is run after every transition, including
    after installing a box but before dropping it. The temporary of
    the first iteration is still a hole. -/
namespace Makoto.S1.HostReserve.VC.Count
open Schema Raw Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {h : Header} {e : Context} {r : Pool}
  {i id : Nat} {fresh grant : Bool}

theorem temporary (bound : i < 2^64) : fits p true 64 ty (temp fresh i) = true := by
  cases fresh
  · exact fitsNum bound
  · rfl

theorem startShape (ok : Active p f h e) (bound : i < 2^64) :
    Calls.shape p (starting e r fresh i).calls = true :=
  shape ok (fitsNum bound) (by cases fresh <;> rfl) rfl (temporary bound)

theorem testShape (ok : Active p f h e) (bound : i < 2^64) :
    Calls.shape p (tested e r fresh i).calls = true :=
  shape ok (fitsNum bound) rfl rfl (temporary bound)

theorem allocationShape (ok : Active p f h e) (bound : i < 2^64) :
    Calls.shape p (allocated e r fresh i id grant).calls = true := by
  apply shape ok (fitsNum bound) rfl _ (temporary bound)
  cases grant
  · rfl
  · simp [resultTy,ty,fits,grantValue,boxed,num,number,Data.inRange,Data.signed,Data.bits]
    omega

theorem emptyShape (ok : Active p f h e) (bound : i < 2^64) :
    Calls.shape p (emptied e r fresh i).calls = true :=
  shape ok (fitsNum bound) rfl rfl (temporary bound)

theorem computedShape (ok : Active p f h e) (bound : i+1 < 2^64) :
    Calls.shape p (computed e r i).calls = true :=
  shape ok (fitsNum bound) rfl rfl (fitsNum (by omega))

#print axioms temporary
#print axioms startShape
#print axioms testShape
#print axioms allocationShape
#print axioms emptyShape
#print axioms computedShape

end Makoto.S1.HostReserve.VC.Count
