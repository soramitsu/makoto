import LocalCSource

/-!
Bind the harness call and the generated append path to both C files.
Each pair shares its common lines. The branches in the literals spell
out all differences, including the extra guards, probes, and macros.
These are source equations for a hand-defined operational fragment.
-/
namespace NativeProof.LocalCAppendText
open LocalCSource (File atLine)

def harnessPlain : File := cSource% "plain/table_cases.c"
def harnessObserved : File := cSource% "observed/table_cases.c"
def programPlain : File := cSource% "plain/process.c"
def programObserved : File := cSource% "observed/process.c"
def payloadPlain : File := cSource% "plain/payload_observe.c"
def payloadObserved : File := cSource% "observed/payload_observe.c"

def system : File :=
  [
    "static void *allocate(size_t count, size_t size) {",
    "    CHECK(inside && count == 1 && !request && size && size <= 48 * MAX_CHAIN);",
    "    request = size;",
    "    if (refused_at == 1) return NULL;",
    "    Block *b = fresh(size);",
    "    bucket_id = b->id;",
    "    return b->ptr;",
    "}"]

def macros : File :=
  [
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

def submit (audit : Bool) : File :=
  [
    "        CHECK(next_cap <= MAX_CHAIN);"] ++
  (if audit then [
      "        lookup_end(slot, c, at, hit, grows, next_cap);"] else []) ++
  [
    "        request = bucket_id = 0;",
    "        mk_opt_mk_vec_uint8_t old = {0};",
    "        uint32_t error = 0;",
    "        inside = 1;"] ++
  (if audit then [
      "        header_image('B', &table); /* header observation */",
      "        local_sample(1, &(key), sizeof(key)); /* local observation */",
      "        local_sample(2, &(value), sizeof(value)); /* local observation */",
      "        if (local_guard(1, !!(insert))) {"] else [
      "        if (insert) {"]) ++
  [
    "            mk_e8 r = mk_fn22(&table, key, value);",
    "            error = r.tag;"] ++
  (if audit then [
      "            if (local_guard(7, !!(!error && r.u.v0.f0.tag))) local_sample(23, &(r.u.v0.f0.value), sizeof(r.u.v0.f0.value)); /* local observation */",
      "            if (local_guard(8, !!(!error))) old = r.u.v0.f0;"] else [
      "            if (!error) old = r.u.v0.f0;"]) ++
  [
    "        } else {",
    "            old = mk_fn24(&table, &key);",
    "        }"] ++
  (if audit then [
      "        if (local_guard(9, !!(old.tag))) local_sample(24, &(old.value), sizeof(old.value)); /* local observation */"] else []) ++
  [
    "        inside = 0;"] ++
  (if audit then [
      "        header_image('E', &table); /* header observation */"] else [])

def checks (audit : Bool) : File :=
  [
    "        CHECK(request == (grows ? next_cap * sizeof(mk_s6) : 0));",
    "        CHECK(error == (uint32_t)(grows && refused_at == 1));",
    "        CHECK(old.tag == hit);",
    "#ifdef CAPTURE_PAYLOADS",
    "        record_reply(error, old);",
    "#endif"] ++
  (if audit then [
      "        if (local_guard(10, !!(!insert))) {"] else [
      "        if (!insert) {"]) ++
  [
    "            check_bytes(key.f0, incoming.key);",
    "            mk_drop_mk_s5(&key);",
    "        }",
    "        printf(\"{\\\"attempts\\\":%d,\\\"requests\\\":[\", request != 0);",
    "        if (request) printf(\"%zu\", request);",
    "        printf(\"],\\\"reply\\\":\\\"%s\\\",\\\"previous\\\":\", error ? \"error\" : \"ok\");"] ++
  (if audit then [
      "        if (local_guard(11, !!(hit))) {"] else [
      "        if (hit) {"]) ++
  [
    "            bytes(old.value, c->entries[at].value);",
    "            mk_drop_mk_vec_uint8_t(&old.value);",
    "            if (insert) c->entries[at].value = incoming.value;",
    "            else {",
    "                --c->len;",
    "                for (; at < c->len; ++at) c->entries[at] = c->entries[at + 1];",
    "            }",
    "        } else {",
    "            printf(\"null\");",
    "            if (insert && !error) {",
    "                if (grows) {",
    "                    c->id = bucket_id;",
    "                    c->cap = next_cap;",
    "                }",
    "                c->entries[c->len++] = incoming;",
    "            }",
    "        }",
    "        snapshot(&table);"]

def reply : File :=
  [
    "static void record_reply(uint32_t error, mk_opt_mk_vec_uint8_t old) {",
    "    fprintf(stderr, \",\\\"request\\\":%zu,\\\"grant\\\":%zu,\\\"error\\\":%s,\\\"previous\\\":\",",
    "            request, bucket_id, error ? \"true\" : \"false\");",
    "    if (old.tag) fprintf(stderr, \"%zu\", owner_of(old.value));",
    "    else fputs(\"null\", stderr);",
    "}"]

def allocate : File :=
  [
    "static inline void *mk_heap_alloc(uint64_t size, uint64_t align) {",
    "    (void)align;",
    "    return calloc(1, size ? (size_t)size : 1);",
    "}"]

def resize (audit : Bool) : File :=
  [
    "static inline void *mk_heap_realloc(void *p, uint64_t old_size, uint64_t new_size, uint64_t align) {",
    "    void *q = mk_heap_alloc(new_size, align);",
    "    if (q && p) {"] ++
  (if audit then [
      "#pragma push_macro(\"memcpy\") /* transfer observation */",
      "#undef memcpy /* transfer observation */",
      "#define memcpy(d,s,n) transfer_copy(0, (d), (s), (n)) /* transfer observation */"] else []) ++
  [
    "        memcpy(q, p, (size_t)(old_size < new_size ? old_size : new_size));"] ++
  (if audit then [
      "#pragma pop_macro(\"memcpy\") /* transfer observation */",
      "        transfer_free(0, p, old_size, align); /* transfer observation */"] else []) ++
  [
    "        free(p);",
    "    }",
    "    return q;",
    "}"]

def reserve (audit : Bool) : File :=
  [
    "static inline void *mk_vec_grow(void *ptr, uint64_t len, uint64_t *cap, uint64_t n, uint64_t size, uint64_t align, uint8_t *ok) {",
    "    const uint64_t limit = UINT64_C(4611686018427387904) / size;",
    "    *ok = 1;",
    "    if (n <= *cap - len) return ptr;",
    "    *ok = 0;",
    "    if (len > limit || n > limit - len) return ptr;",
    "    uint64_t want = len + n;",
    "    uint64_t next = *cap <= limit / 2 && *cap * 2 > want ? *cap * 2 : want;",
    "    void *grown = mk_heap_realloc(*cap ? ptr : 0, *cap * size, next * size, align);",
    "    if (!grown) return ptr;",
    "    *cap = next;"] ++
  (if audit then [
      "    header_word(0, cap, *cap, 0); /* header observation */"] else []) ++
  [
    "    *ok = 1;",
    "    return grown;",
    "}"]

def fn22 (audit : Bool) : File :=
  [
    "static mk_e8 mk_fn22(mk_s4 *restrict v0, mk_s5 v1, mk_vec_uint8_t v2) {"] ++
  (if audit then [
      "    plain_begin(v0, &v1); /* plain observation */"] else []) ++
  [
    "    (void)&v0;",
    "    (void)&v1;",
    "    (void)&v2;",
    "    MK_UNUSED_LOCAL mk_e8 v7, v13, v20, v22;",
    "    MK_UNUSED_LOCAL mk_opt_mk_vec_uint8_t v12, v21;",
    "    MK_UNUSED_LOCAL mk_opt_uint64_t v6;",
    "    MK_UNUSED_LOCAL mk_s6 v15;",
    "    MK_UNUSED_LOCAL mk_s7 v19;",
    "    MK_UNUSED_LOCAL mk_vec_uint8_t v10, v11;",
    "    MK_UNUSED_LOCAL uint64_t v3, v4, v5, v8, v9, v14;",
    "    MK_UNUSED_LOCAL uint8_t v16, v17, v18;"] ++
  (if audit then [
      "    local_sample(3, &(v1), sizeof(v1)); /* local observation */",
      "    local_sample(4, &(v2), sizeof(v2)); /* local observation */"] else []) ++
  [
    "    v3 = mk_fn25(&(v1));",
    "    v4 = v3;",
    "    v5 = (v4) % UINT64_C(4);",
    "    v6 = mk_fn27(&((*v0).f0.data[v5]), &(v1));"] ++
  (if audit then [
      "    plain_result(v6); /* plain observation */",
      "    transfer_search(); /* transfer observation */",
      "    if (local_guard(2, !!((v6).tag))) {"] else [
      "    if ((v6).tag) {"]) ++
  [
    "        v8 = (v6).value;",
    "        v9 = (v4) % UINT64_C(4);",
    "        v10 = mk_fn31(&((*v0).f0.data[v9]), v8, v2);"] ++
  (if audit then [
      "        local_sample(17, &(v10), sizeof(v10)); /* local observation */"] else []) ++
  [
    "        v11 = v10;"] ++
  (if audit then [
      "        local_sample(18, &(v11), sizeof(v11)); /* local observation */"] else []) ++
  [
    "        v12 = (mk_opt_mk_vec_uint8_t){ .tag = 1, .value = v11 };"] ++
  (if audit then [
      "        local_sample(19, &(v12.value), sizeof(v12.value)); /* local observation */"] else []) ++
  [
    "        v13 = (mk_e8){ .tag = UINT32_C(0), .u = { .v0 = { v12 } } };"] ++
  (if audit then [
      "        local_sample(20, &(v13.u.v0.f0.value), sizeof(v13.u.v0.f0.value)); /* local observation */"] else []) ++
  [
    "        v7 = v13;"] ++
  (if audit then [
      "        local_sample(21, &(v7.u.v0.f0.value), sizeof(v7.u.v0.f0.value)); /* local observation */",
      "        local_sample(22, &(v1), sizeof(v1)); /* local observation */"] else []) ++
  [
    "        mk_drop_mk_s5(&(v1));",
    "    }",
    "    else {",
    "        v14 = (v4) % UINT64_C(4);",
    "        v15 = (mk_s6){ v1, v2 };"] ++
  (if audit then [
      "        local_sample(5, &(v15), sizeof(v15)); /* local observation */"] else []) ++
  [
    "        v16 = mk_fn29(&((*v0).f0.data[v14]), v15);",
    "        v17 = v16;",
    "        v18 = !(v17);"] ++
  (if audit then [
      "        if (local_guard(6, !!(v18))) {"] else [
      "        if (v18) {"]) ++
  [
    "            v19 = (mk_s7){0};",
    "            v20 = (mk_e8){ .tag = UINT32_C(1), .u = { .v1 = { v19 } } };",
    "            return v20;",
    "        }",
    "        v21 = (mk_opt_mk_vec_uint8_t){0};",
    "        v22 = (mk_e8){ .tag = UINT32_C(0), .u = { .v0 = { v21 } } };",
    "        v7 = v22;",
    "    }",
    "    return v7;",
    "}"]

def integers : File :=
  [
    "static inline uint64_t mk_i_mask(unsigned width) {",
    "    return UINT64_MAX >> ((64U - width) & 63U);",
    "}",
    "",
    "static inline uint64_t mk_i_narrow(uint64_t x, unsigned width) {",
    "    return x & mk_i_mask(width);",
    "}",
    "",
    "static inline uint64_t mk_i_udivrem(uint64_t a, uint64_t b, int remainder) {",
    "    if (b == 0) return 0;",
    "    return remainder ? a % b : a / b;",
    "}"]

def fn25 (audit : Bool) : File :=
  [
    "static uint64_t mk_fn25(mk_s5 *v0) {"] ++
  (if audit then [
      "    plain_hash(v0); /* plain observation */"] else []) ++
  [
    "    (void)&v0;",
    "    MK_UNUSED_LOCAL uint64_t v1, v2, v3, v4, v5, v7, v8, v9, v11, v12, v13;",
    "    MK_UNUSED_LOCAL uint8_t v6, v10;",
    "    v1 = UINT64_C(0);",
    "    v2 = UINT64_C(0);",
    "    v3 = mk_fn38(&((*v0)));",
    "    v4 = v3;",
    "    v5 = v2;",
    "    for (;;) {",
    "        v6 = ((uint64_t)(v5) < (uint64_t)(v4));",
    "        if (!(v6)) break;",
    "        v7 = v5;",
    "        v8 = mk_i_narrow((uint64_t)(v5) + (uint64_t)(UINT64_C(1)), 64);",
    "        v5 = v8;",
    "        v9 = mk_i_narrow((uint64_t)(v1) * (uint64_t)(UINT64_C(3)), 64);",
    "        v10 = mk_fn33(&((*v0)), v7);",
    "        v11 = mk_i_narrow((uint64_t)(v10), 64);",
    "        v12 = mk_i_narrow((uint64_t)(v9) + (uint64_t)(v11), 64);",
    "        v13 = mk_i_udivrem(v12, UINT64_C(4), 1);",
    "        v1 = v13;",
    "    }",
    "    return v1;",
    "}"]

def fn27 (audit : Bool) : File :=
  [
    "static mk_opt_uint64_t mk_fn27(mk_vec_mk_s6 *v0, mk_s5 *v1) {"] ++
  (if audit then [
      "    plain_bucket('S', v0, (uintptr_t)v1); /* plain observation */"] else []) ++
  [
    "    (void)&v0;",
    "    (void)&v1;",
    "    MK_UNUSED_LOCAL mk_opt_uint64_t v11, v12;",
    "    MK_UNUSED_LOCAL uint64_t v2, v3, v4, v5, v7, v8, v9;",
    "    MK_UNUSED_LOCAL uint8_t v6, v10;",
    "    v2 = UINT64_C(0);",
    "    v3 = ((*v0)).len;",
    "    v4 = v3;",
    "    v5 = v2;",
    "    for (;;) {",
    "        v6 = ((uint64_t)(v5) < (uint64_t)(v4));",
    "        if (!(v6)) break;",
    "        v7 = v5;",
    "        v8 = mk_i_narrow((uint64_t)(v5) + (uint64_t)(UINT64_C(1)), 64);",
    "        v5 = v8;",
    "        v9 = ((v7) < ((*v0)).len ? (v7) : (v7) % (((*v0)).len + (((*v0)).len == 0)));"] ++
  (if audit then [
      "        plain_bucket('P', v0, v9); /* plain observation */"] else []) ++
  [
    "        v10 = mk_fn26(&((*v0).ptr[v9].f0), &((*v1)));",
    "        if (v10) {",
    "            v11 = (mk_opt_uint64_t){ .tag = 1, .value = v7 };",
    "            return v11;",
    "        }",
    "    }",
    "    v12 = (mk_opt_uint64_t){0};",
    "    return v12;",
    "}"]

def fn28 (audit : Bool) : File :=
  [
    "static mk_e9 mk_fn28(mk_vec_mk_s6 *restrict v0, mk_s6 v1) {",
    "    (void)&v0;",
    "    (void)&v1;",
    "    uint8_t v2;",
    "    (void)&v2;",
    "    uint8_t v3;",
    "    (void)&v3;",
    "    uint8_t v4;",
    "    (void)&v4;",
    "    mk_s7 v5;",
    "    (void)&v5;",
    "    mk_e9 v6;",
    "    (void)&v6;",
    "    mk_e9 v7;",
    "    (void)&v7;",
    "     {"] ++
  (if audit then [
      "        local_sample(7, &(v1), sizeof(v1)); /* local observation */"] else []) ++
  [
    "        uint8_t ok;",
    "        ((*v0)).ptr = mk_vec_grow(((*v0)).ptr, ((*v0)).len, &((*v0)).cap, UINT64_C(1), sizeof(mk_s6), _Alignof(mk_s6), &ok);"] ++
  (if audit then [
      "        header_word(1, &v0->ptr, (uintptr_t)v0->ptr, ok); /* header observation */"] else []) ++
  [
    "        v2 = ok;"] ++
  (if audit then [
      "        local_sample(8, &(v1), sizeof(v1)); /* local observation */"] else []) ++
  [
    "    }",
    "    v3 = v2;",
    "    v4 = !(v3);"] ++
  (if audit then [
      "    if (local_guard(4, !!(v4))) {"] else [
      "    if (v4) {"]) ++
  [
    "        v5 = (mk_s7){0};",
    "        v6 = (mk_e9){ .tag = UINT32_C(1), .u = { .v1 = { v5 } } };",
    "        mk_drop_mk_s6(&(v1));",
    "        return v6;",
    "    }",
    "     {"] ++
  (if audit then [
      "        if (local_limit(28, ((*v0)).len, ((*v0)).cap, !!(((*v0)).len >= ((*v0)).cap))) mk_intrinsic_fault();",
      "        transfer_begin(1, &v1, sizeof(v1)); /* transfer observation */"] else [
      "        if (((*v0)).len >= ((*v0)).cap) mk_intrinsic_fault();"]) ++
  [
    "        ((*v0)).ptr[((*v0)).len] = v1;"] ++
  (if audit then [
      "        transfer_end(&v0->ptr[v0->len]); /* transfer observation */"] else []) ++
  [
    "        ((*v0)).len += 1;"] ++
  (if audit then [
      "        header_word(2, &v0->len, v0->len, 0); /* header observation */"] else []) ++
  [
    "    }",
    "    v7 = (mk_e9){ .tag = UINT32_C(0), .u = { .v0 = { (mk_unit){0} } } };",
    "    return v7;",
    "}"]

def fn29 (audit : Bool) : File :=
  [
    "static uint8_t mk_fn29(mk_vec_mk_s6 *restrict v0, mk_s6 v1) {",
    "    (void)&v0;",
    "    (void)&v1;",
    "    mk_e9 v4;",
    "    (void)&v4;",
    "    mk_e9 v5;",
    "    (void)&v5;",
    "    uint8_t v6;",
    "    (void)&v6;"] ++
  (if audit then [
      "    local_sample(6, &(v1), sizeof(v1)); /* local observation */"] else []) ++
  [
    "    v4 = mk_fn28(&((*v0)), v1);",
    "    v5 = v4;"] ++
  (if audit then [
      "    if (local_guard(5, !!((v5).tag == UINT32_C(1)))) {"] else [
      "    if ((v5).tag == UINT32_C(1)) {"]) ++
  [
    "        return 0;",
    "    }",
    "    else {",
    "        return 1;",
    "    }",
    "}"]

def fn33 (audit : Bool) : File :=
  [
    "static uint8_t mk_fn33(mk_s5 *v0, uint64_t v1) {",
    "    (void)&v0;",
    "    (void)&v1;",
    "    uint64_t v2;",
    "    (void)&v2;",
    "    uint8_t v3;",
    "    (void)&v3;",
    "    v2 = ((v1) < ((*v0).f0).len ? (v1) : (v1) % (((*v0).f0).len + (((*v0).f0).len == 0)));",
    "    v3 = (*v0).f0.ptr[v2];"] ++
  (if audit then [
      "    plain_load(v0, v1, v2, v3); /* plain observation */"] else []) ++
  [
    "    return v3;",
    "}"]

def fn38 : File :=
  [
    "static uint64_t mk_fn38(mk_s5 *v0) {",
    "    (void)&v0;",
    "    uint64_t v1;",
    "    (void)&v1;",
    "    v1 = ((*v0).f0).len;",
    "    return v1;",
    "}"]

def Allocator :=
  atLine harnessPlain 53 system ∧
  atLine harnessObserved 54 system ∧
  atLine harnessPlain 83 macros ∧
  atLine harnessObserved 84 macros

def Caller :=
  atLine harnessPlain 273 (submit false) ∧
  atLine harnessObserved 277 (submit true)

def Commit :=
  atLine harnessPlain 286 (checks false) ∧
  atLine harnessObserved 297 (checks true) ∧
  atLine payloadPlain 34 reply ∧
  atLine payloadObserved 34 reply

def Heap :=
  atLine programPlain 74 allocate ∧
  atLine programObserved 79 allocate ∧
  atLine programPlain 78 (resize false) ∧
  atLine programObserved 83 (resize true)

def Grow :=
  atLine programPlain 91 (reserve false) ∧
  atLine programObserved 102 (reserve true)

def Dispatch :=
  atLine programPlain 1035 (fn22 false) ∧
  atLine programObserved 1051 (fn22 true)

def Arithmetic :=
  atLine programPlain 152 integers ∧
  atLine programObserved 164 integers

def Hash :=
  atLine programPlain 1165 (fn25 false) ∧
  atLine programObserved 1207 (fn25 true)

def Search :=
  atLine programPlain 1219 (fn27 false) ∧
  atLine programObserved 1263 (fn27 true)

def Append :=
  atLine programPlain 1245 (fn28 false) ∧
  atLine programObserved 1291 (fn28 true)

def Result :=
  atLine programPlain 1281 (fn29 false) ∧
  atLine programObserved 1333 (fn29 true)

def Key :=
  atLine programPlain 1347 (fn33 false) ∧
  atLine programObserved 1423 (fn33 true) ∧
  atLine programPlain 1478 fn38 ∧
  atLine programObserved 1555 fn38

set_option maxHeartbeats 1000000 in
theorem allocator : Allocator := by
  exact ⟨rfl,rfl,rfl,rfl⟩

set_option maxHeartbeats 1000000 in
theorem caller : Caller := by
  exact ⟨rfl,rfl⟩

set_option maxHeartbeats 1000000 in
theorem commit : Commit := by
  exact ⟨rfl,rfl,rfl,rfl⟩

set_option maxHeartbeats 1000000 in
theorem heap : Heap := by
  exact ⟨rfl,rfl,rfl,rfl⟩

set_option maxHeartbeats 1000000 in
theorem grow : Grow := by
  exact ⟨rfl,rfl⟩

set_option maxHeartbeats 1000000 in
theorem dispatch : Dispatch := by
  exact ⟨rfl,rfl⟩

set_option maxHeartbeats 1000000 in
theorem arithmetic : Arithmetic := by
  exact ⟨rfl,rfl⟩

set_option maxHeartbeats 1000000 in
theorem hash : Hash := by
  exact ⟨rfl,rfl⟩

set_option maxHeartbeats 1000000 in
theorem search : Search := by
  exact ⟨rfl,rfl⟩

set_option maxHeartbeats 1000000 in
theorem append : Append := by
  exact ⟨rfl,rfl⟩

set_option maxHeartbeats 1000000 in
theorem result : Result := by
  exact ⟨rfl,rfl⟩

set_option maxHeartbeats 1000000 in
theorem key : Key := by
  exact ⟨rfl,rfl,rfl,rfl⟩

def Source : Prop :=
  Allocator ∧ Caller ∧ Commit ∧ Heap ∧ Grow ∧ Dispatch ∧ Arithmetic ∧ Hash ∧ Search ∧ Append ∧ Result ∧ Key

theorem source : Source :=
  ⟨allocator,caller,commit,heap,grow,dispatch,arithmetic,hash,search,append,result,key⟩

run_cmd do
  checkNativeProofAxioms ``allocator
  checkNativeProofAxioms ``caller
  checkNativeProofAxioms ``commit
  checkNativeProofAxioms ``heap
  checkNativeProofAxioms ``grow
  checkNativeProofAxioms ``dispatch
  checkNativeProofAxioms ``arithmetic
  checkNativeProofAxioms ``hash
  checkNativeProofAxioms ``search
  checkNativeProofAxioms ``append
  checkNativeProofAxioms ``result
  checkNativeProofAxioms ``key
  checkNativeProofAxioms ``source

end NativeProof.LocalCAppendText
