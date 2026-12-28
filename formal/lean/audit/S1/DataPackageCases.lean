import DataPackage
import DataCertInstance

/-! The release used in DataCertInstance has two functions with bodies. The
    entry point has no obligations but still has to pass the static check and
    have its own row. -/
namespace Makoto.S1.Raw.Full.Goal.Cert.Steps
open Schema
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536

def rows (cs : List Certificate) : List (List Certificate) :=
  [[],[],[],[],[],cs,[]]

theorem callsChecked : Calls.accepts handed program = true := by cbv
theorem acyclic : layered program = true := by cbv

/-- Reduce only the two body checks. Avoid reducing the replay of all ten
    files inside the table expression. -/
theorem allRows {cs : List Certificate} {gs : List Obligation} (made : goals program twice = some gs)
    (passed : coversAll checker cs gs = true) : Package.table (Package.direct checker) program (rows cs) = true := by
  have first : Package.function (Package.direct checker) program twice cs = true := by
    have body : twice.body.isSome = true := rfl
    simp only [Package.function,body,ite_true,made,Package.directRow,passed]
  have last : Package.function (Package.direct checker) program ((program.fns[6]?).getD twice) [] = true := by cbv
  change (Package.function (Package.direct checker) program twice cs &&
    (Package.function (Package.direct checker) program ((program.fns[6]?).getD twice) [] && true)) = true
  rw [first,last]; rfl

variable {base : Bytes} {files : List Bytes}

theorem packageAccepted (released : Released base items files) :
    Package.verifyAt (Package.direct checker) 256 core (rows (certificates (·+3) base items files)) = some program := by
  letI : Meaning := ⟨fun _ _ => .int 0,fun _ _ => True⟩
  obtain ⟨gs,made,passed⟩ := covers released
  have read : decodeAt 256 core = some program := decoded
  simp [Package.verifyAt,read,callsChecked,acyclic,allRows made passed,guard]

theorem packageCorrect [Meaning] (released : Released base items files) :
    (∀ q, Represents core q ↔ q = program) ∧ Package.Correct program :=
  Package.correct (packageAccepted released)

/-- A table truncated after the only nonempty row is rejected. -/
theorem missingLast (cs : List Certificate) :
    Package.table (Package.direct checker) program [[],[],[],[],[],cs] = false := by rfl

theorem extraLast (cs : List Certificate) :
    Package.table (Package.direct checker) program [[],[],[],[],[],cs,[],[]] = false := by rfl

theorem missingProof : Package.table (Package.direct checker) program (rows []) = false := by cbv

theorem spuriousProof (c : Certificate) :
    Package.table (Package.direct checker) program [[c],[],[],[],[],[],[]] = false := by rfl

theorem invalidCore (cs : List Certificate) :
    Package.verify (Package.direct checker) [] (rows cs) = none := by rfl

#print axioms packageCorrect
#print axioms missingLast
#print axioms extraLast
#print axioms missingProof
#print axioms spuriousProof
#print axioms invalidCore
end Makoto.S1.Raw.Full.Goal.Cert.Steps
