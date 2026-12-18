import LocalCDirect
import LocalCTestCases

/-!
Full statement contexts for the eleven guard tests and the four limit
tests. An absent original is checked against adjacent statements in
the original translation unit. Only the test is interpreted here.
-/
namespace NativeProof.LocalCDirect
open LocalCSource (File atLine)
open LocalCFrame (Memory Visible)
open LocalCEvaluation (Policy Files Eval Inserts Ready)
open LocalCTest

private def branch (depth : Nat) (t : String) (tail : String := "{") : File :=
  [String.ofList (List.replicate depth ' ') ++ "if (" ++ t ++ ") " ++ tail]

private def choice (t : String) : File :=
  ["    v5 = (" ++ t ++ " ? (v1) : (v1) % (((*v0)).len + (((*v0)).len == 0)));"]

private def dropBytes (t : String) : File :=
  branch 4 t "mk_heap_free(x->ptr, x->cap * sizeof(uint8_t), _Alignof(uint8_t));"

def boundAt (site : Nat) (plain : Option String) (w : String) : Prop :=
  match site, plain with
  | 1, some t => atLine table 278 (branch 8 t) ∧ atLine harness 286 (branch 8 w)
  | 2, some t => atLine raw 1051 (branch 4 t) ∧ atLine measured 1072 (branch 4 w)
  | 3, some t => atLine raw 1143 (branch 4 t) ∧ atLine measured 1175 (branch 4 w)
  | 4, some t => atLine raw 1267 (branch 4 t) ∧ atLine measured 1316 (branch 4 w)
  | 5, some t => atLine raw 1292 (branch 4 t) ∧ atLine measured 1345 (branch 4 w)
  | 6, some t => atLine raw 1067 (branch 8 t) ∧ atLine measured 1095 (branch 8 w)
  | 7, none =>
    atLine table 280 ["            error = r.tag;", "            if (!error) old = r.u.v0.f0;"] ∧
    atLine harness 288 ["            error = r.tag;", "            if (" ++ w ++
      ") local_sample(23, &(r.u.v0.f0.value), sizeof(r.u.v0.f0.value)); /* local observation */"]
  | 8, some t =>
    atLine table 281 (branch 12 t "old = r.u.v0.f0;") ∧
    atLine harness 290 (branch 12 w "old = r.u.v0.f0;")
  | 9, none =>
    atLine table 284 ["        }", "        inside = 0;"] ∧
    atLine harness 293 ["        }", "        if (" ++ w ++
      ") local_sample(24, &(old.value), sizeof(old.value)); /* local observation */",
      "        inside = 0;"]
  | 10, some t => atLine table 292 (branch 8 t) ∧ atLine harness 303 (branch 8 w)
  | 11, some t => atLine table 299 (branch 8 t) ∧ atLine harness 310 (branch 8 w)
  | 28, some t =>
    atLine raw 1274 (branch 8 t "mk_intrinsic_fault();") ∧
    atLine measured 1323 (branch 8 w "mk_intrinsic_fault();")
  | 31, some t => atLine raw 1324 (choice t) ∧ atLine measured 1386 (choice w)
  | 32, some t =>
    atLine raw 1338 (branch 8 t "mk_intrinsic_fault();") ∧
    atLine measured 1403 (branch 8 w "mk_intrinsic_fault();")
  | 41, some t => atLine raw 192 (dropBytes t) ∧ atLine measured 206 (dropBytes w)
  | _, _ => False

set_option maxHeartbeats 1000000 in
theorem liveSites (row : Nat × Option String × String) (hit : row ∈ siteSources) :
    boundAt row.1 row.2.1 row.2.2 := by
  simp only [siteSources, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

theorem directDecision {v : Visible} {m : Memory} {a b : Nat}
    (p : Policy) (f : Files) (o : Order)
    (row : Nat × Option String × String) (hit : row ∈ siteSources)
    (ok : ValidSite v m row.1 a b) :
    boundAt row.1 row.2.1 row.2.2 ∧
    renderBound row.1 a b true = row.2.1 ∧ renderBound row.1 a b false = some row.2.2 ∧
    ∃ t, siteTest row.1 a b = some t ∧
      if additional row.1 then
        Inserts v (.done ()) (extraTest v o t) ∧ Ready p (extraTest v o t) m f
      else
        Inserts v (run v o (erase t)) (run v o t) ∧ Ready p (run v o t) m f := by
  obtain ⟨plain, wrapped⟩ := matchesBound a b row hit
  refine ⟨liveSites row hit, plain, wrapped, ?_⟩
  cases known : siteTest row.1 a b with
  | none => simp [renderBound, known] at wrapped
  | some t => exact ⟨t, rfl, siteDecision p f o known ok⟩

-- Pin the bodies used by the operand contracts, including CHECKs
-- that depend on private logger state. We assume these calls succeed.
def guardFile : File := cSource% "observed/local_guard_observe.c"
def limitFile : File := cSource% "observed/local_limit_observe.c"
def predicateFile : File := cSource% "observed/local_predicate_observe.c"
def lookupFile : File := cSource% "observed/local_lookup_observe.c"

theorem helperTests :
    atLine harness 237 ["#include \"local_lookup_observe.c\"", "#include \"local_predicate_observe.c\""] ∧
    guardFile = [
      "// The argument is the truth value of the entire original C condition.",
      "// In particular, the optional field in guard 7 is still short-circuited.",
      "static int local_guard(unsigned site, int taken) {",
      "    CHECK(row && row <= ROWS && (taken == 0 || taken == 1));",
      "    transfer_open();",
      "    CHECK(fprintf(transfer_log, \"G %zu %zu %u %d\", row, event_count, site, taken) > 0);",
      "    transfer_close();",
      "    return taken;",
      "}"] ∧
    limitFile = [
      "// The final table cleanup is outside the 35 direct calls.",
      "static int local_limit(unsigned site, uint64_t left, uint64_t right, int taken) {",
      "    if (row <= ROWS) {",
      "        CHECK(row && (taken == 0 || taken == 1));",
      "        transfer_open();",
      "        CHECK(fprintf(transfer_log, \"D %zu %zu %u %\" PRIu64 \" %\" PRIu64 \" %d\",",
      "                      row, event_count, site, left, right, taken) > 0);",
      "        transfer_close();",
      "    }",
      "    return taken;",
      "}"] ∧
    predicateFile = [
      "// Each call wraps one operand of && or ||. The original expression",
      "// computes truth once. The extra length samples are diagnostic.",
      "static int lookup_predicate(size_t index, unsigned site, uint64_t stored,",
      "                            uint64_t query, int truth) {",
      "    CHECK(index < MAX_CHAIN && 1 <= site && site <= 3);",
      "    CHECK(stored <= MAX_BYTES && query <= MAX_BYTES && (truth == 0 || truth == 1));",
      "    lookup_site('P');",
      "    CHECK(fprintf(lookup_log, \" %zu %u %\" PRIu64 \" %\" PRIu64 \" %d\\n\",",
      "                  index, site, stored, query, truth) > 0);",
      "    return truth;",
      "}"] ∧
    atLine lookupFile 7 [
  "static void lookup_site(char tag) {",
  "    CHECK(!inside && row && row <= ROWS && lookup_log);",
  "    // The shared transfer file fixes each lookup event relative to",
  "    // the entry image and the generated call, even at a shared tick.",
  "    transfer_open();",
  "    CHECK(fprintf(transfer_log, \"U %zu %zu %c\", row, event_count, tag) > 0);",
  "    transfer_close();",
  "    CHECK(fprintf(lookup_log, \"%c %zu %zu\", tag, row, event_count) > 0);",
  "}"] ∧
    atLine lookupFile 63 [
      "static int lookup_compare(const uint8_t *left, const uint8_t *right, size_t n) {",
      "    CHECK(left && right && n && n <= MAX_BYTES);",
      "    int result = memcmp(left, right, n);",
      "    lookup_site('C');",
      "    CHECK(fprintf(lookup_log, \" %\" PRIuPTR \" %\" PRIuPTR \" %zu %d\\n\",",
      "                  (uintptr_t)left, (uintptr_t)right, n, result ? 1 : 2) > 0);",
      "    return result;",
      "}"] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

run_cmd do
  checkNativeProofAxioms ``liveSites
  checkNativeProofAxioms ``directDecision
  checkNativeProofAxioms ``helperTests

end NativeProof.LocalCDirect
