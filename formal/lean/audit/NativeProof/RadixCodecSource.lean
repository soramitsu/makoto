/- Generated from the raw Ukehi codec matcher by radix_codec_rules.py. -/
import audit.NativeProof.RadixSyntax
namespace NativeProof.RadixSyntax

def codecMinimum : Int := 2
def cursorFuel : Nat := 64
def rangeAlias (_zero value : α) : α := value
def rangeJoin (both : α → α → α) (condition branch : α) : α := both condition branch
def codecYes (f : Head) (s at_ v r : E) : E :=
  .ite (.bin .lt v r) (.bin .eq (.bin .get s at_) v) (.ite (.bin .eq (.bin .get s at_) (.bin .add r (.bin .mod v r))) (.call3 f s (.bin .add at_ (.num 1)) (.bin .div v r)) .no)

def wrapperBody (common digit : Prop) (mode : Bool)
    (at_ end_ width count read value : Int) : Prop :=
  (common ∧ (((mode=true) → ((end_ = (at_ + width)) ∧ digit)) ∧ ((¬mode=true) → ((end_ = (at_ + count)) ∧ (read = value)))))

end NativeProof.RadixSyntax
