import HostLedgerDeclRows
import HostLedgerDeclExamples

/-! Regenerate and prove the specification, lemma and example questions
    separately from the laws used at call sites in the executable bodies. -/
namespace Makoto.S1.HostReserve.VC.Package.Ledger
open Schema Raw Full Raw.Full.Goal
set_option autoImplicit false

def declarations := DeclarationRows.declarations Decl.recipes Decl.examples
abbrev Declarations [Meaning] := DeclarationRows.Declarations

theorem proved [m : Meaning] {p : Schema.Program} (eqs : Follows p m)
    (ok : declarations p = true) : Declarations p :=
  DeclarationRows.proved eqs (Decl.verified eqs) ok

#print axioms proved
end Makoto.S1.HostReserve.VC.Package.Ledger
