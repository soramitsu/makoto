import Transitive
import Lean
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Norito.Release.StreamingHeader
open Norito.Native.Flow
def wrapper : Array Nat := #@0@
def header : Array Nat := #@1@
def readWordCode : Array Nat := #@2@
@3@
theorem wrapperBinds : defaultTarget @4@ wrapper = some (@5@,67108864) := by decide +kernel
theorem sitesBind : wordSite header @5@ @7@ 23 = some @6@ ∧
    wordSite header @5@ @8@ 31 = some @6@ := by decide +kernel
theorem savedMaximum : header[@9@]? = some 0xaa0203f4 := by decide +kernel
theorem guardBinds : maxBranch header @5@ @10@ = some (@11@,@12@) := by decide +kernel
theorem fastReadBinds : fastReader readWordCode @6@ = true := by decide +kernel
@13@def mutant := header.set! @14@ @15@
theorem mutationDenied : maxBranch mutant @5@ @10@ = none ∧
    admitsColumn (@16@%16) 3 3 = true ∧ admitsColumn (@15@%16) 3 3 = false := by decide +kernel
end Norito.Release.StreamingHeader
