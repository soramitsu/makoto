import OpenLoansVerified
import OpenLoansLedger

/-! Combine the two package theorems with explicit interpretations.
The checker never switches interpretations after a failed replay. -/
namespace Makoto.S1.CoreVC.Native.OpenLoans
open Bridge
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

variable {k : Model} {prelude : List UInt8} {pkg : Published.Package}
    {p : Schema.Program} {ds : Mutable.Table}

theorem sound (ok : check k prelude pkg = true) :
    (∃ p, Decoded pkg p) ∧ ∀ p, Decoded pkg p →
      ∃ ds, Ledger k prelude pkg ds ∧ Mutable.OpenLoans.Verified p ds := by
  obtain ⟨p,t,read,lowered,record⟩ := ledger ok
  obtain ⟨_,generated,valid⟩ := validity record
  refine ⟨⟨p,read⟩,?_⟩
  intro q projected
  cases read.unique projected
  exact ⟨t,record,Mutable.OpenLoans.fromGoals lowered generated valid⟩

theorem checked (ok : check k prelude pkg = true) (read : Decoded pkg p)
    (lowered : Mutable.OpenLoans.decode p = some ds) :
    Ledger k prelude pkg ds ∧ Mutable.OpenLoans.Verified p ds := by
  obtain ⟨_,record,good⟩ := (sound ok).2 p read
  cases Option.some.inj (good.decoded.symm.trans lowered)
  exact ⟨record,good⟩

theorem unsupported (read : Decoded pkg p) (bad : Mutable.OpenLoans.decode p = none) :
    check k prelude pkg ≠ true := by
  intro ok
  obtain ⟨_,_,good⟩ := (sound ok).2 p read
  exact absurd (bad.symm.trans good.decoded) (by simp)

theorem incorrect (read : Decoded pkg p) (lowered : Mutable.OpenLoans.decode p = some ds)
    (bad : ¬ Makoto.S1.Correct (Mutable.program ds)) : check k prelude pkg ≠ true :=
  fun ok => bad (checked ok read lowered).2.correct

inductive Profile where
  | scalar (m : OpenCore.Mode)
  | loans

def accepts (k : Model) (prelude : List UInt8) (pkg : Published.Package) : Profile → Bool
  | .scalar m => OpenCore.check m k prelude pkg
  | .loans => check k prelude pkg

def Guarantees (k : Model) (prelude : List UInt8) (pkg : Published.Package) (p : Schema.Program) :
    Profile → Prop
  | .scalar m => OpenCore.Ledger m k prelude pkg p ∧ OpenCore.Verified p
  | .loans => ∃ ds, Ledger k prelude pkg ds ∧ Mutable.OpenLoans.Verified p ds

theorem family (profile : Profile) (ok : accepts k prelude pkg profile = true) :
    (∃ p, Decoded pkg p) ∧ ∀ p, Decoded pkg p → Guarantees k prelude pkg p profile := by
  cases profile with
  | scalar m =>
    obtain ⟨source,all⟩ := OpenCore.sound (m := m) (k := k) (prelude := prelude) (pkg := pkg) ok
    exact ⟨source,fun p read => ⟨(all p read).1,(all p read).2.1⟩⟩
  | loans => exact sound ok

#print axioms sound
#print axioms checked
#print axioms unsupported
#print axioms incorrect
#print axioms family
end Makoto.S1.CoreVC.Native.OpenLoans
