import LocalCSource

/-!
Refusal in mk_fn28 enters mk_drop_mk_s6. The append source equations
already pin that branch. Check the reachable drop helpers, both finds,
the two journals and the System deallocation against both source trees.
-/
namespace NativeProof.LocalCCleanupText
open LocalCSource (File atLine)

def process_plain : File := cSource% "plain/process.c"
def process_observed : File := cSource% "observed/process.c"
def table_cases_plain : File := cSource% "plain/table_cases.c"
def table_cases_observed : File := cSource% "observed/table_cases.c"
def arena_observe_plain : File := cSource% "plain/arena_observe.c"
def arena_observe_observed : File := cSource% "observed/arena_observe.c"
def payload_observe_plain : File := cSource% "plain/payload_observe.c"
def payload_observe_observed : File := cSource% "observed/payload_observe.c"

def pairDropLines (audit : Bool) : File :=
  if audit then [
    "static void mk_drop_mk_s6(mk_s6 *x) {",
    "    if (row <= ROWS) local_sample(39, &(*x), sizeof(*x)); /* local observation */",
    "    mk_drop_mk_s5(&(x->f0));",
    "    mk_drop_mk_vec_uint8_t(&(x->f1));",
    "}"] else [
    "static void mk_drop_mk_s6(mk_s6 *x) {",
    "    mk_drop_mk_s5(&(x->f0));",
    "    mk_drop_mk_vec_uint8_t(&(x->f1));",
    "}"]

def PairDrop :=
  atLine process_plain 208 (pairDropLines false) ∧
  atLine process_observed 222 (pairDropLines true)

def vectorsLines (audit : Bool) : File :=
  if audit then [
    "static void mk_drop_mk_s5(mk_s5 *x) {",
    "    if (row <= ROWS) local_sample(40, &(*x), sizeof(*x)); /* local observation */",
    "    mk_drop_mk_vec_uint8_t(&(x->f0));",
    "}",
    "static void mk_drop_mk_vec_uint8_t(mk_vec_uint8_t *x) {",
    "    if (row <= ROWS) local_sample(41, &(*x), sizeof(*x)); /* local observation */",
    "    if (local_limit(41, x->cap, 0, !!(x->cap))) mk_heap_free(x->ptr, x->cap * sizeof(uint8_t), _Alignof(uint8_t));",
    "}"] else [
    "static void mk_drop_mk_s5(mk_s5 *x) {",
    "    mk_drop_mk_vec_uint8_t(&(x->f0));",
    "}",
    "static void mk_drop_mk_vec_uint8_t(mk_vec_uint8_t *x) {",
    "    if (x->cap) mk_heap_free(x->ptr, x->cap * sizeof(uint8_t), _Alignof(uint8_t));",
    "}"]

def Vectors :=
  atLine process_plain 188 (vectorsLines false) ∧
  atLine process_observed 200 (vectorsLines true)

def heapLines (audit : Bool) : File :=
  if audit then [
    "static inline void mk_heap_free(void *p, uint64_t size, uint64_t align) {",
    "    (void)size;",
    "    (void)align;",
    "    transfer_free(1, p, size, align); /* transfer observation */",
    "    free(p);",
    "}"] else [
    "static inline void mk_heap_free(void *p, uint64_t size, uint64_t align) {",
    "    (void)size;",
    "    (void)align;",
    "    free(p);",
    "}"]

def Heap :=
  atLine process_plain 86 (heapLines false) ∧
  atLine process_observed 96 (heapLines true)

def searchLines : File := [
  "static Block *find(void *ptr) {",
  "    size_t i = 0;",
  "    while (i < live && blocks[i].ptr != ptr) ++i;",
  "    CHECK(i < live);",
  "    return &blocks[i];",
  "}"]

def Search :=
  atLine table_cases_plain 45 searchLines ∧
  atLine table_cases_observed 46 searchLines

def deallocateLines : File := [
  "static void release(void *ptr) {",
  "    Block *b = find(ptr);",
  "#ifdef CAPTURE_PAYLOADS",
  "    record_release(b);",
  "#endif",
  "#ifdef CAPTURE_ARENA",
  "    capture_event('F', b);",
  "#endif",
  "#ifdef REUSE_ARENA",
  "    slot_release(b);",
  "#endif",
  "    *b = blocks[--live];",
  "#ifndef REUSE_ARENA",
  "    free(ptr);",
  "#endif",
  "}"]

def Deallocate :=
  atLine table_cases_plain 66 deallocateLines ∧
  atLine table_cases_observed 67 deallocateLines

def checkedLines : File := [
  "#undef calloc",
  "#undef free",
  "#define calloc allocate",
  "#ifdef CAPTURE_ARENA",
  "// The generated helpers discard size and alignment before calling",
  "// libc. Capture the in-scope parameters at the two free sites.",
  "// mk_heap_free shadows size, mk_heap_realloc shadows old_size.",
  "enum { size = 0, old_size = 0 };",
  "static void checked_release(void *p, uint64_t extent, uint64_t alignment) {",
  "    const Block *b = find(p);",
  "    CHECK(extent == b->size);",
  "    CHECK(alignment == (b->size <= MAX_BYTES ? _Alignof(uint8_t) : _Alignof(uint64_t)));",
  "    release(p);",
  "}",
  "#define free(p) checked_release((p), size + old_size, align)",
  "#else",
  "#define free release",
  "#endif",
  "#define main store_entry",
  "#include \"process.c\"",
  "#undef main",
  "#undef free",
  "#undef calloc"]

def Checked :=
  atLine table_cases_plain 83 checkedLines ∧
  atLine table_cases_observed 84 checkedLines

def journalLines : File := [
  "static void record_release(const Block *b) {",
  "    CHECK(ndrops < LIMIT);",
  "    CHECK(b->size <= MAX_BYTES || b->size % sizeof(mk_s6) == 0);",
  "    drops[ndrops++] = (Drop){b->id, inside, b->size <= MAX_BYTES};",
  "}"]

def Journal :=
  atLine payload_observe_plain 11 journalLines ∧
  atLine payload_observe_observed 11 journalLines

def captureLines : File := [
  "static void capture_event(char op, const Block *b) {",
  "    CHECK(event_count < LIMIT);",
  "    events[event_count++] = (ArenaEvent){op, b->id, (uintptr_t)b->ptr, b->size};",
  "}"]

def Capture :=
  atLine arena_observe_plain 16 captureLines ∧
  atLine arena_observe_observed 16 captureLines

set_option maxHeartbeats 1000000 in
theorem pairDrop : PairDrop := by
  exact ⟨rfl,rfl⟩

set_option maxHeartbeats 1000000 in
theorem vectors : Vectors := by
  exact ⟨rfl,rfl⟩

set_option maxHeartbeats 1000000 in
theorem heap : Heap := by
  exact ⟨rfl,rfl⟩

set_option maxHeartbeats 1000000 in
theorem search : Search := by
  exact ⟨rfl,rfl⟩

set_option maxHeartbeats 1000000 in
theorem deallocate : Deallocate := by
  exact ⟨rfl,rfl⟩

set_option maxHeartbeats 1000000 in
theorem checked : Checked := by
  exact ⟨rfl,rfl⟩

set_option maxHeartbeats 1000000 in
theorem journal : Journal := by
  exact ⟨rfl,rfl⟩

set_option maxHeartbeats 1000000 in
theorem capture : Capture := by
  exact ⟨rfl,rfl⟩

def Source := PairDrop ∧ Vectors ∧ Heap ∧ Search ∧ Deallocate ∧ Checked ∧ Journal ∧ Capture

theorem source : Source :=
  ⟨pairDrop,vectors,heap,search,deallocate,checked,journal,capture⟩

run_cmd do
  checkNativeProofAxioms ``pairDrop
  checkNativeProofAxioms ``vectors
  checkNativeProofAxioms ``heap
  checkNativeProofAxioms ``search
  checkNativeProofAxioms ``deallocate
  checkNativeProofAxioms ``checked
  checkNativeProofAxioms ``journal
  checkNativeProofAxioms ``capture
  checkNativeProofAxioms ``source

end NativeProof.LocalCCleanupText
