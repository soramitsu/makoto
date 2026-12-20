import LocalCSource

/-!
Pin both copies of the four end-of-row calls, including the loop exits,
short circuits, filters and counter resets. The payload and arena files
are included in both translation units under the audit configuration.
-/
namespace NativeProof.LocalCSnapshotText
open LocalCSource (File atLine)

def table_cases_plain : File := cSource% "plain/table_cases.c"
def table_cases_observed : File := cSource% "observed/table_cases.c"
def payload_observe_plain : File := cSource% "plain/payload_observe.c"
def payload_observe_observed : File := cSource% "observed/payload_observe.c"
def arena_observe_plain : File := cSource% "plain/arena_observe.c"
def arena_observe_observed : File := cSource% "observed/arena_observe.c"

def Descriptors :=
  atLine table_cases_plain 138 ["static size_t descriptors;"] ∧
  atLine table_cases_observed 139 ["static size_t descriptors;"]

def bucketsLines : File := [
  "typedef struct { size_t key, value; } Entry;",
  "typedef struct {",
  "    size_t id, len, cap;",
  "    Entry entries[MAX_CHAIN];",
  "} Chain;",
  "static Chain owners[4];",
  "",
  "static void snapshot(const mk_s4 *table) {",
  "    printf(\",\\\"buckets\\\":[\");",
  "    for (size_t i = 0; i < 4; ++i) {",
  "        mk_vec_mk_s6 c = table->f0.data[i];",
  "        Chain *want = &owners[i];",
  "        CHECK(c.len == want->len && c.cap == want->cap);",
  "        if (c.cap) claim(c.ptr, c.cap * sizeof(mk_s6), want->id);",
  "        else CHECK(!c.ptr);",
  "        if (i) putchar(',');",
  "        putchar('[');",
  "        for (size_t j = 0; j < c.len; ++j) {",
  "            const unsigned char *raw = (const unsigned char *)&c.ptr[j];",
  "            descriptor(raw, c.ptr[j].f0.f0);",
  "            descriptor(raw + 24, c.ptr[j].f1);",
  "            descriptors += 2;",
  "            if (j) putchar(',');",
  "            putchar('[');",
  "            bytes(c.ptr[j].f0.f0, want->entries[j].key);",
  "            putchar(',');",
  "            bytes(c.ptr[j].f1, want->entries[j].value);",
  "            putchar(']');",
  "        }",
  "        putchar(']');",
  "    }",
  "    printf(\"],\\\"capacity\\\":[\");",
  "    for (size_t i = 0; i < 4; ++i) printf(\"%s%zu\", i ? \",\" : \"\", (size_t)table->f0.data[i].cap);",
  "    printf(\"]}\\n\");",
  "    // The caller already released its borrowed query and returned value.",
  "    for (size_t i = 0; i < live; ++i) {",
  "        CHECK(blocks[i].claimed);",
  "        blocks[i].claimed = 0;",
  "    }",
  "}"]

def Buckets :=
  atLine table_cases_plain 195 bucketsLines ∧
  atLine table_cases_observed 196 bucketsLines

def callsLines : File := [
  "        snapshot(&table);",
  "#ifdef CAPTURE_PAYLOADS",
  "        record_snapshot(&table);",
  "#endif",
  "#ifdef CAPTURE_ARENA",
  "        print_events();",
  "#endif",
  "#ifdef CAPTURE_ARENA_FIELDS",
  "        print_fields();",
  "#endif",
  "    }"]

def Calls :=
  atLine table_cases_plain 317 callsLines ∧
  atLine table_cases_observed 328 callsLines

def idsLines : File := [
  "static void release_ids(int during_call, int payload) {",
  "    int first = 1;",
  "    fputc('[', stderr);",
  "    for (size_t j = 0; j < ndrops; ++j) {",
  "        Drop d = drops[j];",
  "        if (d.during_call != during_call || (payload >= 0 && d.payload != payload)) continue;",
  "        fprintf(stderr, \"%s%zu\", first ? \"\" : \",\", d.id);",
  "        first = 0;",
  "    }",
  "    fputc(']', stderr);",
  "}"]

def Ids :=
  atLine payload_observe_plain 43 idsLines ∧
  atLine payload_observe_observed 43 idsLines

def reportLines : File := [
  "static void record_snapshot(const mk_s4 *table) {",
  "    for (size_t j = 0; j < ndrops; ++j) CHECK(drops[j].during_call || drops[j].payload);",
  "    fputs(\",\\\"inside\\\":\", stderr);",
  "    release_ids(1, 1);",
  "    fputs(\",\\\"caller\\\":\", stderr);",
  "    release_ids(0, 1);",
  "    fputs(\",\\\"retired\\\":\", stderr);",
  "    release_ids(1, 0);",
  "    ndrops = 0;",
  "    fputs(\",\\\"buckets\\\":[\", stderr);",
  "    for (size_t i = 0; i < 4; ++i) {",
  "        mk_vec_mk_s6 c = table->f0.data[i];",
  "        if (i) fputc(',', stderr);",
  "        fputc('[', stderr);",
  "        for (size_t j = 0; j < c.len; ++j) {",
  "            const mk_s6 *e = &c.ptr[j];",
  "            fprintf(stderr, \"%s[%zu,%zu]\", j ? \",\" : \"\", owner_of(e->f0.f0), owner_of(e->f1));",
  "        }",
  "        fputc(']', stderr);",
  "    }",
  "    fputs(\"],\\\"storage\\\":[\", stderr);",
  "    for (size_t i = 0; i < 4; ++i) {",
  "        mk_vec_mk_s6 c = table->f0.data[i];",
  "        size_t id = c.cap ? find(c.ptr)->id : 0;",
  "        fprintf(stderr, \"%s%zu\", i ? \",\" : \"\", id);",
  "    }",
  "    fputs(\"]}\\n\", stderr);",
  "}"]

def Report :=
  atLine payload_observe_plain 55 reportLines ∧
  atLine payload_observe_observed 55 reportLines

def eventsLines : File := [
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
  "}",
  "",
  "static void print_events(void) {",
  "    for (size_t i = 0; i < event_count; ++i) {",
  "        ArenaEvent e = events[i];",
  "        fprintf(stderr, \"%c %zu %\" PRIuPTR \" %zu\\n\", e.op, e.id, e.address, e.size);",
  "    }",
  "    event_count = 0;",
  "}"]

def Events :=
  atLine arena_observe_plain 6 eventsLines ∧
  atLine arena_observe_observed 6 eventsLines

def fieldsLines : File := [
  "#ifdef CAPTURE_ARENA_FIELDS",
  "// The snapshot walks only live entries, key before value. Copy each",
  "// descriptor from its position in the bucket while the JSON line is open.",
  "typedef struct {",
  "    uintptr_t address;",
  "    unsigned char bytes[24];",
  "} ArenaField;",
  "",
  "static ArenaField fields[4 * MAX_CHAIN * 2];",
  "static size_t field_count;",
  "",
  "static void capture_field(const unsigned char *raw) {",
  "    CHECK(field_count < sizeof(fields) / sizeof(fields[0]));",
  "    ArenaField *f = &fields[field_count++];",
  "    f->address = (uintptr_t)raw;",
  "    memcpy(f->bytes, raw, sizeof(f->bytes));",
  "}",
  "",
  "static void print_fields(void) {",
  "    static const char hex[] = \"0123456789abcdef\";",
  "    for (size_t i = 0; i < field_count; ++i) {",
  "        const ArenaField *f = &fields[i];",
  "        char text[2 * sizeof(f->bytes) + 1];",
  "        for (size_t j = 0; j < sizeof(f->bytes); ++j) {",
  "            text[2 * j] = hex[f->bytes[j] >> 4];",
  "            text[2 * j + 1] = hex[f->bytes[j] & 15];",
  "        }",
  "        text[sizeof(text) - 1] = '\\0';",
  "        fprintf(stderr, \"D %\" PRIuPTR \" %s\\n\", f->address, text);",
  "    }",
  "    field_count = 0;",
  "}",
  "#endif"]

def Fields :=
  atLine arena_observe_plain 29 fieldsLines ∧
  atLine arena_observe_observed 29 fieldsLines

set_option maxHeartbeats 1000000 in
theorem buckets : Buckets := by
  exact ⟨rfl,rfl⟩

set_option maxHeartbeats 1000000 in
theorem calls : Calls := by
  exact ⟨rfl,rfl⟩

set_option maxHeartbeats 1000000 in
theorem ids : Ids := by
  exact ⟨rfl,rfl⟩

set_option maxHeartbeats 1000000 in
theorem report : Report := by
  exact ⟨rfl,rfl⟩

set_option maxHeartbeats 1000000 in
theorem events : Events := by
  exact ⟨rfl,rfl⟩

set_option maxHeartbeats 1000000 in
theorem fields : Fields := by
  exact ⟨rfl,rfl⟩

set_option maxHeartbeats 1000000 in
theorem descriptors : Descriptors := by
  exact ⟨rfl,rfl⟩

def Source := Descriptors ∧ Buckets ∧ Calls ∧ Ids ∧ Report ∧ Events ∧ Fields

theorem source : Source :=
  ⟨descriptors,buckets,calls,ids,report,events,fields⟩

run_cmd do
  checkNativeProofAxioms ``descriptors
  checkNativeProofAxioms ``buckets
  checkNativeProofAxioms ``calls
  checkNativeProofAxioms ``ids
  checkNativeProofAxioms ``report
  checkNativeProofAxioms ``events
  checkNativeProofAxioms ``fields
  checkNativeProofAxioms ``source

end NativeProof.LocalCSnapshotText
