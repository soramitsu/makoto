/- Generated from the verifier's actual recursive expression builders. -/
import audit.NativeProof.RadixSyntax
namespace NativeProof.RadixSyntax

def minimum : Int := 2
def maximum : Int := 65536
def powerGuard (base n : E) : E := (.bin .conj (.bin .gt base (.num 0)) (.bin .ge n (.num 0)))
def powerYes (f : Head) (base n : E) : E :=
  (.ite (.bin .eq n (.num 0)) (.num 1) (.bin .mul base (.call2 f base (.bin .sub n (.num 1)))))
def widthYes (f : Head) (v bound : E) : E :=
  (.ite (.bin .lt v bound) (.num 1) (.bin .add (.num 1) (.call1 f (.bin .div v bound))))
def markedYes (f : Head) (s at_ n b m v : E) : E :=
  (.ite (.bin .eq n (.num 0)) .yes (.ite (.bin .eq (.bin .get s at_) (.bin .add m (.bin .mod v b))) (.call6 f s (.bin .add at_ (.num 1)) (.bin .sub n (.num 1)) b m (.bin .div v b)) .no))
def bounds (s at_ : E) : E := (.ite (.bin .le (.num 0) at_) (.bin .lt at_ (.len s)) .no)
def shortYes (f : Head) (s at_ v b : E) : E :=
  (.ite (.bin .lt v b) (.bin .eq (.bin .get s at_) v) (.ite (.bin .eq (.bin .get s at_) (.bin .add b (.bin .mod v b))) (.call3 f s (.bin .add at_ (.num 1)) (.bin .div v b)) .no))

end NativeProof.RadixSyntax
