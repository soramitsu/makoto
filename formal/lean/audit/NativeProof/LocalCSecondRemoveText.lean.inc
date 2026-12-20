import LocalCSource

/-!
Pin both generated mk_fn24 bodies including the observer edits and
the C caller's claim and check_bytes helpers. The generated hash,
empty search, caller branch and drop are also pinned by the existing
append and cleanup source equations.
-/
namespace NativeProof.LocalCSecond.RemoveText
open LocalCSource (File atLine)

def programPlain : File := cSource% "plain/process.c"
def programObserved : File := cSource% "observed/process.c"
def harnessPlain : File := cSource% "plain/table_cases.c"
def harnessObserved : File := cSource% "observed/table_cases.c"

def ordinary : File := [
    "static mk_opt_mk_vec_uint8_t mk_fn24(mk_s4 *restrict v0, mk_s5 *v1) {",
    "    (void)&v0;",
    "    (void)&v1;",
    "    MK_UNUSED_LOCAL mk_opt_mk_vec_uint8_t v6, v15;",
    "    MK_UNUSED_LOCAL mk_opt_uint64_t v5;",
    "    MK_UNUSED_LOCAL mk_s6 v9, v10;",
    "    MK_UNUSED_LOCAL mk_vec_uint8_t v11, v12, v13, v14;",
    "    MK_UNUSED_LOCAL uint64_t v2, v3, v4, v7, v8;",
    "    v2 = mk_fn25(&((*v1)));",
    "    v3 = v2;",
    "    v4 = (v3) % UINT64_C(4);",
    "    v5 = mk_fn27(&((*v0).f0.data[v4]), &((*v1)));",
    "    if ((v5).tag) {",
    "        v7 = (v5).value;",
    "        v8 = (v3) % UINT64_C(4);",
    "        v9 = mk_fn32(&((*v0).f0.data[v8]), v7);",
    "        v10 = v9;",
    "        v11 = (mk_vec_uint8_t){0};",
    "        v12 = v11;",
    "         {",
    "            mk_vec_uint8_t previous = v10.f1;",
    "            v10.f1 = v12;",
    "            v13 = previous;",
    "        }",
    "        v14 = v13;",
    "        v15 = (mk_opt_mk_vec_uint8_t){ .tag = 1, .value = v14 };",
    "        mk_drop_mk_s6(&(v10));",
    "        v6 = v15;",
    "    }",
    "    else {",
    "        v6 = (mk_opt_mk_vec_uint8_t){0};",
    "    }",
    "    return v6;",
    "}"]

def instrumented : File := [
    "static mk_opt_mk_vec_uint8_t mk_fn24(mk_s4 *restrict v0, mk_s5 *v1) {",
    "    plain_begin(v0, v1); /* plain observation */",
    "    (void)&v0;",
    "    (void)&v1;",
    "    MK_UNUSED_LOCAL mk_opt_mk_vec_uint8_t v6, v15;",
    "    MK_UNUSED_LOCAL mk_opt_uint64_t v5;",
    "    MK_UNUSED_LOCAL mk_s6 v9, v10;",
    "    MK_UNUSED_LOCAL mk_vec_uint8_t v11, v12, v13, v14;",
    "    MK_UNUSED_LOCAL uint64_t v2, v3, v4, v7, v8;",
    "    local_sample(3, &(*v1), sizeof(*v1)); /* local observation */",
    "    v2 = mk_fn25(&((*v1)));",
    "    v3 = v2;",
    "    v4 = (v3) % UINT64_C(4);",
    "    v5 = mk_fn27(&((*v0).f0.data[v4]), &((*v1)));",
    "    plain_result(v5); /* plain observation */",
    "    transfer_search(); /* transfer observation */",
    "    if (local_guard(3, !!((v5).tag))) {",
    "        v7 = (v5).value;",
    "        v8 = (v3) % UINT64_C(4);",
    "        v9 = mk_fn32(&((*v0).f0.data[v8]), v7);",
    "        local_sample(29, &(v9), sizeof(v9)); /* local observation */",
    "        v10 = v9;",
    "        local_sample(30, &(v10), sizeof(v10)); /* local observation */",
    "        v11 = (mk_vec_uint8_t){0};",
    "        local_sample(31, &(v11), sizeof(v11)); /* local observation */",
    "        v12 = v11;",
    "        local_sample(32, &(v12), sizeof(v12)); /* local observation */",
    "         {",
    "            mk_vec_uint8_t previous = v10.f1;",
    "            local_sample(33, &(previous), sizeof(previous)); /* local observation */",
    "            v10.f1 = v12;",
    "            local_sample(34, &(v10), sizeof(v10)); /* local observation */",
    "            v13 = previous;",
    "            local_sample(35, &(v13), sizeof(v13)); /* local observation */",
    "        }",
    "        v14 = v13;",
    "        local_sample(36, &(v14), sizeof(v14)); /* local observation */",
    "        v15 = (mk_opt_mk_vec_uint8_t){ .tag = 1, .value = v14 };",
    "        local_sample(37, &(v15.value), sizeof(v15.value)); /* local observation */",
    "        mk_drop_mk_s6(&(v10));",
    "        v6 = v15;",
    "        local_sample(38, &(v6.value), sizeof(v6.value)); /* local observation */",
    "    }",
    "    else {",
    "        v6 = (mk_opt_mk_vec_uint8_t){0};",
    "    }",
    "    return v6;",
    "}"]

def claim : File := [
    "static Block *claim(void *ptr, size_t size, size_t id) {",
    "    Block *b = find(ptr);",
    "    CHECK(!b->claimed && b->id == id && b->size == size);",
    "    b->claimed = 1;",
    "    return b;",
    "}",
    "",
    "static void check_bytes(mk_vec_uint8_t v, size_t id) {",
    "    CHECK(v.len <= MAX_BYTES && v.cap == v.len);",
    "    if (!id) {",
    "        CHECK(!v.len && !v.ptr);",
    "        return;",
    "    }",
    "    Block *b = claim(v.ptr, v.len, id);",
    "    CHECK(!memcmp(v.ptr, b->original, v.len));",
    "}"]

def Dispatch :=
  atLine programPlain 1131 ordinary ∧ atLine programObserved 1159 instrumented

def Query :=
  atLine harnessPlain 165 claim ∧ atLine harnessObserved 166 claim

def Source := Dispatch ∧ Query

set_option maxHeartbeats 1000000 in
theorem dispatch : Dispatch := by
  exact ⟨rfl,rfl⟩

set_option maxHeartbeats 1000000 in
theorem query : Query := by
  exact ⟨rfl,rfl⟩

theorem source : Source := ⟨dispatch,query⟩

run_cmd do
  checkNativeProofAxioms ``dispatch
  checkNativeProofAxioms ``query
  checkNativeProofAxioms ``source

end NativeProof.LocalCSecond.RemoveText
