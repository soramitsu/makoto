import LocalCDirect
import LocalCSplice

/-!
The pair in each source equation contains every line, including
unchanged runs and all inserted literals. Only the typed edits have
the operational interpretation proved in the corresponding modules.
-/
namespace NativeProof.LocalCDirect
open LocalCSource (File)
open LocalCSplice

def locals : File := cSource% "observed/local_observe.c"
def headers : File := cSource% "observed/header_observe.c"

def sampleUnit : File := [
  "// Included after the transfer observer in a disposable direct-table build.",
  "// Read only the vector or pair at the named site. Never load the enclosing",
  "// option or enum as bytes, or revisit a released allocation.",
  "static void local_sample(unsigned site, const void *p, size_t n) {",
  "    CHECK(p && (n == 24 || n == 48) && row && row <= ROWS);",
  "    transfer_open();",
  "    CHECK(fprintf(transfer_log, \"L %zu %zu %u %\" PRIuPTR \" %zu \",",
  "                  row, event_count, site, (uintptr_t)p, n) > 0);",
  "    transfer_hex(p, n);",
  "    transfer_close();",
  "}"]

def headerUnit : File := [
  "// In a disposable copy of the linked helpers, share the transfer log so",
  "// two actions between the same pair of allocator events remain ordered.",
  "_Static_assert(sizeof(mk_s4) == 96, \"table layout\");",
  "_Static_assert(sizeof(uintptr_t) == sizeof(uint64_t), \"header address width\");",
  "",
  "static void header_image(char phase, const mk_s4 *table) {",
  "    transfer_open();",
  "    CHECK(fprintf(transfer_log, \"%c %zu %zu %\" PRIuPTR \" \",",
  "                  phase, row, event_count, (uintptr_t)table) > 0);",
  "    transfer_hex(table, sizeof(*table));",
  "    transfer_close();",
  "}",
  "",
  "// The old allocation may already be gone when mk_vec_grow updates cap.",
  "// Observe only the assigned word. Do not load the enclosing header here.",
  "static void header_word(unsigned site, const void *field, uint64_t value, unsigned ok) {",
  "    CHECK(inside && field);",
  "    transfer_open();",
  "    CHECK(fprintf(transfer_log, \"W %zu %zu %u %\" PRIuPTR \" %\" PRIu64 \" %u\",",
  "                  row, event_count, site, (uintptr_t)field, value, ok) > 0);",
  "    transfer_close();",
  "}"]

theorem localLibrary : locals = sampleUnit := by rfl
theorem headerLibrary : headers = headerUnit := by rfl

set_option maxRecDepth 12000 in
theorem processEdits : Fits program raw measured := by exact ⟨rfl, rfl⟩

theorem tableEdits : Fits driver table harness := by exact ⟨rfl, rfl⟩

open LocalCImages LocalCSample in
theorem everySample {s : LocalCSample.Site} (site : s ∈ samples)
    (v : LocalCFrame.Visible) (p : LocalCEvaluation.Policy) (f : LocalCEvaluation.Files)
    {m : LocalCFrame.Memory} {c : LocalCTransferLog.Clock} {test : Bool} {slot : Nat}
    (live : enabled s c test = true → CanOpen c ∧ c.row ≤ 35 ∧ Live s m slot) :
    Fits program raw measured ∧ Fits driver table harness ∧
    (statement s ∈ measured ∨ statement s ∈ harness) ∧
    locals = sampleUnit ∧ transfers = LocalCGrammar.transferUnit LocalCHex.body ∧
    Certified v p m f (execute s c test slot) (result s p m f c test slot) :=
  ⟨processEdits, tableEdits, locations site processEdits tableEdits,
    localLibrary, helper, reached site v p f live⟩

run_cmd do
  checkNativeProofAxioms ``localLibrary
  checkNativeProofAxioms ``headerLibrary
  checkNativeProofAxioms ``processEdits
  checkNativeProofAxioms ``tableEdits
  checkNativeProofAxioms ``everySample

end NativeProof.LocalCDirect
