import LocalCSource

/-!
The two builds share these C productions. Read the actual plain and
observed inputs separately. Every slice below is checked against the
same literal on both sides, except for the first extra observer call.
The final equations cover only the identified insertion statements.
-/
namespace NativeProof.LocalCInputText
open LocalCSource (File atLine)

def table : File := cSource% "plain/table_cases.c"
def harness : File := cSource% "observed/table_cases.c"
def raw : File := cSource% "plain/process.c"
def measured : File := cSource% "observed/process.c"
def arenaPlain : File := cSource% "plain/arena_observe.c"
def arenaObserved : File := cSource% "observed/arena_observe.c"
def payloadPlain : File := cSource% "plain/payload_observe.c"
def payloadObserved : File := cSource% "observed/payload_observe.c"

def globals : File := [
  "enum { ROWS = 35, MAX_BYTES = 8, MAX_CHAIN = 8, LIMIT = 80 };",
  "static size_t row;",
  "#define CHECK(x) do { if (!(x)) { \\",
  "    fprintf(stderr, \"table call %zu line %d: %s\\n\", row, __LINE__, #x); exit(1); \\",
  "} } while (0)",
  "",
  "// A reused address gets a new ID. Empty vectors have no buffer and ID 0.",
  "typedef struct {",
  "    void *ptr;",
  "    size_t size, id;",
  "    unsigned char original[MAX_BYTES];",
  "    int claimed;",
  "} Block;",
  "",
  "static Block blocks[LIMIT];",
  "static size_t live, serial, request, refused_at, bucket_id;",
  "static int inside;",
  "",
  "#ifdef CAPTURE_ARENA",
  "#include \"arena_observe.c\"",
  "#endif"]

def register : File := [
  "static Block *fresh(size_t size) {",
  "    CHECK(size && live < LIMIT);",
  "#ifdef REUSE_ARENA",
  "    void *p = slot_alloc(size, serial + 1);",
  "#else",
  "    void *p = calloc(1, size);",
  "#endif",
  "    CHECK(p);",
  "    Block *b = &blocks[live++];",
  "    *b = (Block){.ptr = p, .size = size, .id = ++serial};",
  "#ifdef CAPTURE_ARENA",
  "    capture_event('A', b);",
  "#endif",
  "    return b;",
  "}",
  "",
  "static Block *find(void *ptr) {",
  "    size_t i = 0;",
  "    while (i < live && blocks[i].ptr != ptr) ++i;",
  "    CHECK(i < live);",
  "    return &blocks[i];",
  "}"]

def includeProcess : File := [
  "#define main store_entry",
  "#include \"process.c\"",
  "#undef main",
  "#undef free",
  "#undef calloc"]

def scan : File := [
  "static size_t number(void) {",
  "    size_t n;",
  "    CHECK(scanf(\"%zu\", &n) == 1);",
  "    return n;",
  "}",
  "",
  "// Input ownership is registered but never consumes a failure index.",
  "static mk_vec_uint8_t input(size_t *id) {",
  "    size_t n = number();",
  "    CHECK(!inside && n <= MAX_BYTES);",
  "    if (!n) {",
  "        *id = 0;",
  "        return (mk_vec_uint8_t){0};",
  "    }",
  "    Block *b = fresh(n);",
  "    for (size_t i = 0; i < n; ++i) {",
  "        size_t x = number();",
  "        CHECK(x <= 255);",
  "        b->original[i] = (unsigned char)x;",
  "    }",
  "    memcpy(b->ptr, b->original, n);",
  "    *id = b->id;",
  "    return (mk_vec_uint8_t){b->ptr, n, n};",
  "}"]

def chains : File := [
  "#ifdef CAPTURE_PAYLOADS",
  "#include \"payload_observe.c\"",
  "#endif",
  "",
  "// Predict transfers of existing buffers from the pre-call matches.",
  "// Replacing keeps the old key. Removing shifts all following identities.",
  "typedef struct { size_t key, value; } Entry;",
  "typedef struct {",
  "    size_t id, len, cap;",
  "    Entry entries[MAX_CHAIN];",
  "} Chain;",
  "static Chain owners[4];"]

def row : File := [
  "int main(void) {",
  "#ifdef REUSE_ARENA",
  "    start_arena();",
  "#endif",
  "    mk_s4 table = mk_fn21();",
  "    const size_t count = number();",
  "#ifdef CAPTURE_PAYLOADS",
  "    CHECK(count <= ROWS && !live);",
  "#else",
  "    CHECK(count == ROWS && !live);",
  "#endif",
  "    for (row = 1; row <= count; ++row) {",
  "        size_t insert = number();",
  "        refused_at = number();",
  "        CHECK(insert <= 1 && refused_at <= 2);",
  "        Entry incoming = {0};",
  "        mk_s5 key = {input(&incoming.key)};",
  "        mk_vec_uint8_t value = {0};",
  "        if (insert) value = input(&incoming.value);",
  "#ifdef CAPTURE_PAYLOADS",
  "        record_inputs(key.f0, insert, value);",
  "#endif",
  ""]

def appendChain : File := [
  "            if (insert && !error) {",
  "                if (grows) {",
  "                    c->id = bucket_id;",
  "                    c->cap = next_cap;",
  "                }",
  "                c->entries[c->len++] = incoming;",
  "            }"]

def events : File := [
  "typedef struct {",
  "    char op;",
  "    size_t id;",
  "    uintptr_t address;",
  "    size_t size;",
  "} ArenaEvent;",
  "",
  "static ArenaEvent events[LIMIT];",
  "static size_t event_count;",
  "",
  "static void capture_event(char op, const Block *b) {",
  "    CHECK(event_count < LIMIT);",
  "    events[event_count++] = (ArenaEvent){op, b->id, (uintptr_t)b->ptr, b->size};",
  "}"]

def drops : File := [
  "typedef struct {",
  "    size_t id;",
  "    int during_call, payload;",
  "} Drop;",
  "",
  "static Drop drops[LIMIT];",
  "static size_t ndrops;"]

def record : File := [
  "static size_t owner_of(mk_vec_uint8_t v) {",
  "    if (!v.cap) {",
  "        CHECK(!v.len && !v.ptr);",
  "        return 0;",
  "    }",
  "    Block *b = find(v.ptr);",
  "    CHECK(v.len <= v.cap && v.cap == b->size && b->size <= MAX_BYTES);",
  "    return b->id;",
  "}",
  "",
  "static void record_inputs(mk_vec_uint8_t key, size_t insert, mk_vec_uint8_t value) {",
  "    CHECK(!ndrops);",
  "    fprintf(stderr, \"{\\\"key\\\":%zu,\\\"value\\\":\", owner_of(key));",
  "    if (insert) fprintf(stderr, \"%zu\", owner_of(value));",
  "    else fputs(\"null\", stderr);",
  "}"]

def setCapacity : File := [
  "    *cap = next;"]

def buildTable : File := [
  "static mk_s4 mk_fn21(void) {",
  "    mk_vec_mk_s6 v0;",
  "    (void)&v0;",
  "    mk_vec_mk_s6 v1;",
  "    (void)&v1;",
  "    mk_vec_mk_s6 v2;",
  "    (void)&v2;",
  "    mk_vec_mk_s6 v3;",
  "    (void)&v3;",
  "    mk_a4_mk_vec_mk_s6 v4;",
  "    (void)&v4;",
  "    mk_s4 v5;",
  "    (void)&v5;",
  "    v0 = (mk_vec_mk_s6){0};",
  "    v1 = (mk_vec_mk_s6){0};",
  "    v2 = (mk_vec_mk_s6){0};",
  "    v3 = (mk_vec_mk_s6){0};",
  "    v4 = (mk_a4_mk_vec_mk_s6){ .data = { v0, v1, v2, v3 } };",
  "    v5 = (mk_s4){ v4 };",
  "    return v5;",
  "}"]

def setPointer : File := [
  "        ((*v0)).ptr = mk_vec_grow(((*v0)).ptr, ((*v0)).len, &((*v0)).cap, UINT64_C(1), sizeof(mk_s6), _Alignof(mk_s6), &ok);"]

def setPair : File := [
  "        ((*v0)).ptr[((*v0)).len] = v1;"]

def setLength : File := [
  "        ((*v0)).len += 1;"]

def bounds (logged : Bool) : File :=
  let compare := "((*v0)).len >= ((*v0)).cap"
  let test := if logged then
    "local_limit(28, ((*v0)).len, ((*v0)).cap, !!(" ++ compare ++ "))"
    else compare
  ["        if (" ++ test ++ ") mk_intrinsic_fault();"]

def Setup :=
  atLine table 7 globals ∧ atLine harness 8 globals ∧
  atLine table 101 includeProcess ∧ atLine harness 102 includeProcess ∧
  atLine table 189 chains ∧ atLine harness 190 chains

def Alloc := atLine table 29 register ∧ atLine harness 30 register

def Input := atLine table 140 scan ∧ atLine harness 141 scan

def Owner :=
  atLine payloadPlain 3 drops ∧ atLine payloadObserved 3 drops ∧
  atLine payloadPlain 17 record ∧ atLine payloadObserved 17 record

def Arena := atLine arenaPlain 6 events ∧ atLine arenaObserved 6 events

def Constructor := atLine raw 1014 buildTable ∧ atLine measured 1030 buildTable

def FirstRow :=
  atLine table 236 (row ++ ["        size_t slot = 0;"]) ∧
  atLine harness 239 (row ++ ["        lookup_begin(&key.f0);", "        size_t slot = 0;"])

def AppendTable := atLine table 309 appendChain ∧ atLine harness 320 appendChain

def AppendProcess :=
  atLine raw 101 setCapacity ∧ atLine measured 112 setCapacity ∧
  atLine raw 1262 setPointer ∧ atLine measured 1309 setPointer ∧
  atLine raw 1274 (bounds false) ∧ atLine measured 1323 (bounds true) ∧
  atLine raw 1275 setPair ∧ atLine measured 1325 setPair ∧
  atLine raw 1276 setLength ∧ atLine measured 1327 setLength

theorem setup : Setup := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem alloc : Alloc := by
  exact ⟨rfl,rfl⟩

theorem input : Input := by
  exact ⟨rfl,rfl⟩

theorem owner : Owner := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem arena : Arena := by
  exact ⟨rfl,rfl⟩

theorem constructor : Constructor := by
  exact ⟨rfl,rfl⟩

theorem firstRow : FirstRow := by
  exact ⟨rfl,rfl⟩

theorem appendTable : AppendTable := by
  exact ⟨rfl,rfl⟩

set_option maxHeartbeats 1000000 in
theorem appendProcess : AppendProcess := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def Source : Prop :=
  Setup ∧ Alloc ∧ Input ∧ Owner ∧ Arena ∧ Constructor ∧ FirstRow ∧ AppendTable ∧ AppendProcess

theorem source : Source :=
  ⟨setup,alloc,input,owner,arena,constructor,firstRow,appendTable,appendProcess⟩

run_cmd do
  checkNativeProofAxioms ``setup
  checkNativeProofAxioms ``alloc
  checkNativeProofAxioms ``input
  checkNativeProofAxioms ``owner
  checkNativeProofAxioms ``arena
  checkNativeProofAxioms ``constructor
  checkNativeProofAxioms ``firstRow
  checkNativeProofAxioms ``appendTable
  checkNativeProofAxioms ``appendProcess
  checkNativeProofAxioms ``source

end NativeProof.LocalCInputText
