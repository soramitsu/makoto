import LocalCGrammar
import LocalCTestLookup

/-!
Source obligations are elaborated in the directory of the two translation
units. File constants contain the complete lines as read by cSource%.
-/
namespace NativeProof.LocalCDirect
open LocalCSource (File atLine)
open LocalCGrammar
open LocalCFrame (Memory Visible Agree)
open LocalCEvaluation (Policy Files Eval Ready Inserts matchesFiles)

def raw : File := cSource% "plain/process.c"
def measured : File := cSource% "observed/process.c"
def table : File := cSource% "plain/table_cases.c"
def harness : File := cSource% "observed/table_cases.c"
def transfers : File := cSource% "observed/transfer_observe.c"

theorem includes :
    atLine measured 74 [
  "#include \"transfer_observe.c\" /* transfer observation */",
  "#include \"header_observe.c\" /* header observation */",
  "#include \"local_observe.c\" /* local observation */",
  "#include \"local_guard_observe.c\"",
  "#include \"local_limit_observe.c\""] ∧
    atLine table 7 ["enum { ROWS = 35, MAX_BYTES = 8, MAX_CHAIN = 8, LIMIT = 80 };"] ∧
    atLine harness 8 ["enum { ROWS = 35, MAX_BYTES = 8, MAX_CHAIN = 8, LIMIT = 80 };"] := by
  exact ⟨rfl, rfl, rfl⟩

theorem helper : transfers = transferUnit LocalCHex.body := by rfl

theorem callers (s : Site) : siteAt raw measured s := by
  cases s <;> exact ⟨rfl, rfl⟩

-- This gives a derivation from a production for the unmodified call
-- and the macro-wrapped call, with their common argument values.
theorem transfer {v : Visible} {m t : Memory} {f g : Files} {c : LocalCTransferLog.Clock}
    {d s n : Nat} (p : Policy) (site : Site)
    (clock : LocalCTransferLog.ValidClock c)
    (valid : LocalCMove.Valid v m d s n (allowOverlap (primitive site)))
    (mem : Agree v m t) (io : matchesFiles f g) :
    ∃ b, transfers = transferUnit b ∧ siteAt raw measured site ∧
    let overlap := allowOverlap (primitive site)
    let original := LocalCMove.original d s n overlap
    let instrumented := operational b site c d s n
    let e := LocalCMove.effect m d s n overlap
    let a := LocalCFrame.Action.move d s n overlap
    let final := LocalCFrame.install m a e
    Inserts v original instrumented ∧ Ready p instrumented t g ∧ e.result = .address d ∧
    Eval p original m f e final f [.access a e] ∧
    ∃ u h, Eval p instrumented t g e u h [.access a e] ∧ Agree v final u ∧ matchesFiles f h :=
  ⟨LocalCHex.body, helper, callers site, evaluated p site clock valid mem io⟩

def condition (text : String) : File := ["            if (" ++ text ++ ") break;"]

theorem lookupText :
    atLine table 267 (condition LocalCTest.originalSource) ∧
    atLine harness 271 (condition LocalCTest.observedSource) := by
  exact ⟨rfl, rfl⟩

open LocalCTest in
theorem lookupCondition {v : Visible} {m : Memory} {a s q : Nat}
    (p : Policy) (f : Files) (o : Order) (ok : Valid v m a s q)
    (distinct : [a,s,q,s+8,q+8].Nodup) :
    ∃ original instrumented,
      atLine table 267 (condition original) ∧ atLine harness 271 (condition instrumented) ∧
      renderTest (slotName a s q) (lookup a s q) = some instrumented ∧
      renderTest (slotName a s q) (erase (lookup a s q)) = some original ∧
      Inserts v (run v o (erase (lookup a s q))) (run v o (lookup a s q)) ∧
      Ready p (run v o (lookup a s q)) m f :=
  ⟨originalSource, observedSource, lookupText.1, lookupText.2,
    (matchesSlots distinct).1, (matchesSlots distinct).2, lookupReady p f o ok⟩

run_cmd do
  checkNativeProofAxioms ``includes
  checkNativeProofAxioms ``helper
  checkNativeProofAxioms ``callers
  checkNativeProofAxioms ``transfer
  checkNativeProofAxioms ``lookupText
  checkNativeProofAxioms ``lookupCondition

end NativeProof.LocalCDirect
