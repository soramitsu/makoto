import LoanLoopsBytes

/-! Kernel applications for both captured programs. Reuse only the
earlier kernel recognition and the checked byte-to-program projections. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck
open Control Steps Contracts
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

set_option maxHeartbeats 150000000

def first : Recognize.Shape := ⟨Recognize.normal .innerLoop,2⟩
def second : Recognize.Shape := ⟨Recognize.normal Release.fragment,3⟩

def earlier : Report := ⟨first,(inspect program first).getD []⟩
def newer : Report := ⟨second,(inspect Release.actual second).getD []⟩

theorem read_earlier : inspect program first = some earlier.entries := by core_refl
theorem read_newer : inspect Release.actual second = some newer.entries := by core_refl

theorem old_sites : earlier.entries.map (fun d => (d.site,d.slot)) = [(3,4),(9,7)] := by core_refl
theorem new_sites : newer.entries.map (fun d => (d.site,d.slot)) = [(3,4),(12,8)] := by core_refl

theorem old_ok : checkTree Nested.bytes Nested.tree = some earlier :=
  tree_iff.mpr ⟨Nested.encoded,program,Nested.decoded,
    verify_iff.mpr ⟨Recognize.earlier,read_earlier⟩⟩

theorem new_ok : checkTree Release.bytes Release.tree = some newer :=
  tree_iff.mpr ⟨Release.encoded,Release.actual,Release.received,
    verify_iff.mpr ⟨Recognize.latest,read_newer⟩⟩

theorem both : Bound Nested.bytes earlier ∧ Bound Release.bytes newer :=
  ⟨certified old_ok,certified new_ok⟩

#print axioms old_sites
#print axioms new_sites
#print axioms both
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck
