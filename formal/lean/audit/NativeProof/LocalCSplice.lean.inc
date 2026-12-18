import LocalCGrammar
import LocalCSample

/-!
Reconstruct both complete main files. A retained run consumes exactly
the same lines in both versions. A replacement names both sides. The
two wrapped primitives and every local_sample statement are rendered
from their typed operands. Other changes have explicit literal text,
including changes with no operational proof here.
-/
namespace NativeProof.LocalCSplice
open LocalCSource (File)

inductive Edit where
  | keep (count : Nat)
  | change (before after : File)
  | transfer (site : LocalCGrammar.Site)
  | sample (site : LocalCSample.Site)

def consume : Edit → Nat
  | .keep n => n
  | .change a _ => a.length
  | .transfer _ => 1
  | .sample _ => 0

def render (input : File) : Edit → File × File
  | .keep n => (input.take n, input.take n)
  | .change a b => (a,b)
  | .transfer site => ([LocalCGrammar.call site], LocalCGrammar.expansion site)
  | .sample s => ([], [LocalCSample.statement s])

def rebuild : List Edit → File → File × File
  | [], _ => ([], [])
  | e :: es, input =>
    let h := render input e
    let t := rebuild es (input.drop (consume e))
    (h.1 ++ t.1, h.2 ++ t.2)

def Fits (edits : List Edit) (a b : File) :=
  (edits.map consume).sum = a.length ∧ rebuild edits a = (a,b)

def program : List Edit := [
  .keep 73,
  .change [] ["#include \"transfer_observe.c\" /* transfer observation */",
      "#include \"header_observe.c\" /* header observation */",
      "#include \"local_observe.c\" /* local observation */",
      "#include \"local_guard_observe.c\"",
      "#include \"local_limit_observe.c\""],
  .keep 7,
  .transfer .growth,
  .change [] ["        transfer_free(0, p, old_size, align); /* transfer observation */"],
  .keep 7,
  .change [] ["    transfer_free(1, p, size, align); /* transfer observation */"],
  .keep 13,
  .change [] ["    header_word(0, cap, *cap, 0); /* header observation */"],
  .keep 87,
  .sample ⟨1, .row, 40, true, "x", .key⟩,
  .keep 3,
  .sample ⟨1, .row, 41, true, "x", .vector⟩,
  .change ["    if (x->cap) mk_heap_free(x->ptr, x->cap * sizeof(uint8_t), _Alignof(uint8_t));"]
    ["    if (local_limit(41, x->cap, 0, !!(x->cap))) mk_heap_free(x->ptr, x->cap * sizeof(uint8_t), _Alignof(uint8_t));"],
  .keep 16,
  .sample ⟨1, .row, 39, true, "x", .pair⟩,
  .keep 805,
  .change [] ["#include \"plain_observe.c\" /* plain observation */"],
  .keep 22,
  .change [] ["    plain_begin(v0, &v1); /* plain observation */"],
  .keep 11,
  .sample ⟨1, .always, 3, false, "v1", .key⟩,
  .sample ⟨1, .always, 4, false, "v2", .vector⟩,
  .keep 4,
  .change ["    if ((v6).tag) {"]
    ["    plain_result(v6); /* plain observation */",
      "    transfer_search(); /* transfer observation */",
      "    if (local_guard(2, !!((v6).tag))) {"],
  .keep 3,
  .sample ⟨2, .always, 17, false, "v10", .vector⟩,
  .keep 1,
  .sample ⟨2, .always, 18, false, "v11", .vector⟩,
  .keep 1,
  .sample ⟨2, .always, 19, false, "v12", .value⟩,
  .keep 1,
  .sample ⟨2, .always, 20, false, "v13", .result⟩,
  .keep 1,
  .sample ⟨2, .always, 21, false, "v7", .result⟩,
  .sample ⟨2, .always, 22, false, "v1", .key⟩,
  .keep 5,
  .sample ⟨2, .always, 5, false, "v15", .pair⟩,
  .keep 3,
  .change ["        if (v18) {"]
    ["        if (local_guard(6, !!(v18))) {"],
  .keep 64,
  .change [] ["    plain_begin(v0, v1); /* plain observation */"],
  .keep 7,
  .sample ⟨1, .always, 3, true, "v1", .key⟩,
  .keep 4,
  .change ["    if ((v5).tag) {"]
    ["    plain_result(v5); /* plain observation */",
      "    transfer_search(); /* transfer observation */",
      "    if (local_guard(3, !!((v5).tag))) {"],
  .keep 3,
  .sample ⟨2, .always, 29, false, "v9", .pair⟩,
  .keep 1,
  .sample ⟨2, .always, 30, false, "v10", .pair⟩,
  .keep 1,
  .sample ⟨2, .always, 31, false, "v11", .vector⟩,
  .keep 1,
  .sample ⟨2, .always, 32, false, "v12", .vector⟩,
  .keep 2,
  .sample ⟨3, .always, 33, false, "previous", .vector⟩,
  .keep 1,
  .sample ⟨3, .always, 34, false, "v10", .pair⟩,
  .keep 1,
  .sample ⟨3, .always, 35, false, "v13", .vector⟩,
  .keep 2,
  .sample ⟨2, .always, 36, false, "v14", .vector⟩,
  .keep 1,
  .sample ⟨2, .always, 37, false, "v15", .value⟩,
  .keep 2,
  .sample ⟨2, .always, 38, false, "v6", .value⟩,
  .keep 7,
  .change [] ["    plain_hash(v0); /* plain observation */"],
  .keep 24,
  .change [] ["    plain_compare(v0, v1); /* plain observation */"],
  .keep 30,
  .change [] ["    plain_bucket('S', v0, (uintptr_t)v1); /* plain observation */"],
  .keep 16,
  .change [] ["        plain_bucket('P', v0, v9); /* plain observation */"],
  .keep 25,
  .sample ⟨2, .always, 7, false, "v1", .pair⟩,
  .keep 2,
  .change [] ["        header_word(1, &v0->ptr, (uintptr_t)v0->ptr, ok); /* header observation */"],
  .keep 1,
  .sample ⟨2, .always, 8, false, "v1", .pair⟩,
  .keep 3,
  .change ["    if (v4) {"]
    ["    if (local_guard(4, !!(v4))) {"],
  .keep 6,
  .change ["        if (((*v0)).len >= ((*v0)).cap) mk_intrinsic_fault();"]
    ["        if (local_limit(28, ((*v0)).len, ((*v0)).cap, !!(((*v0)).len >= ((*v0)).cap))) mk_intrinsic_fault();",
      "        transfer_begin(1, &v1, sizeof(v1)); /* transfer observation */"],
  .keep 1,
  .change [] ["        transfer_end(&v0->ptr[v0->len]); /* transfer observation */"],
  .keep 1,
  .change [] ["        header_word(2, &v0->len, v0->len, 0); /* header observation */"],
  .keep 13,
  .sample ⟨1, .always, 6, false, "v1", .pair⟩,
  .keep 2,
  .change ["    if ((v5).tag == UINT32_C(1)) {"]
    ["    if (local_guard(5, !!((v5).tag == UINT32_C(1)))) {"],
  .keep 9,
  .sample ⟨1, .always, 10, false, "v1", .vector⟩,
  .keep 5,
  .change [] ["        transfer_begin(5, &v0->f1, sizeof(v0->f1)); /* transfer observation */"],
  .keep 1,
  .change [] ["        transfer_end(&previous); /* transfer observation */"],
  .sample ⟨2, .always, 11, false, "previous", .vector⟩,
  .sample ⟨2, .always, 12, false, "v1", .vector⟩,
  .change [] ["        transfer_begin(2, &v1, sizeof(v1)); /* transfer observation */"],
  .keep 1,
  .change [] ["        transfer_end(&v0->f1); /* transfer observation */"],
  .keep 1,
  .sample ⟨2, .always, 13, false, "v4", .vector⟩,
  .keep 2,
  .sample ⟨1, .always, 14, false, "v5", .vector⟩,
  .keep 12,
  .change ["    v5 = ((v1) < ((*v0)).len ? (v1) : (v1) % (((*v0)).len + (((*v0)).len == 0)));"]
    ["    v5 = (local_limit(31, v1, ((*v0)).len, !!((v1) < ((*v0)).len)) ? (v1) : (v1) % (((*v0)).len + (((*v0)).len == 0)));"],
  .sample ⟨1, .always, 9, false, "v2", .vector⟩,
  .keep 1,
  .sample ⟨1, .always, 15, false, "v6", .vector⟩,
  .keep 1,
  .sample ⟨1, .always, 16, false, "v7", .vector⟩,
  .keep 11,
  .change ["        if (at >= ((*v0)).len) mk_intrinsic_fault();"]
    ["        if (local_limit(32, at, ((*v0)).len, !!(at >= ((*v0)).len))) mk_intrinsic_fault();",
      "        transfer_begin(3, &v0->ptr[at], sizeof(mk_s6)); /* transfer observation */"],
  .keep 1,
  .change [] ["        transfer_end(&removed); /* transfer observation */"],
  .sample ⟨2, .always, 25, false, "removed", .pair⟩,
  .transfer .shift,
  .keep 1,
  .change [] ["        header_word(3, &v0->len, v0->len, 0); /* header observation */"],
  .sample ⟨2, .always, 26, false, "removed", .pair⟩,
  .keep 1,
  .sample ⟨2, .always, 27, false, "v4", .pair⟩,
  .keep 2,
  .sample ⟨1, .always, 28, false, "v5", .pair⟩,
  .keep 11,
  .change [] ["    plain_load(v0, v1, v2, v3); /* plain observation */"],
  .keep 166]

def driver : List Edit := [
  .keep 5,
  .change [] ["#include \"local_output_observe.c\""],
  .keep 230,
  .change [] ["#include \"local_lookup_observe.c\"",
      "#include \"local_predicate_observe.c\""],
  .keep 23,
  .change [] ["        lookup_begin(&key.f0);"],
  .keep 1,
  .change ["        for (size_t i = 0; i < key.f0.len; ++i) slot = (3 * slot + key.f0.ptr[i]) % 4;"]
    ["        for (size_t i = 0; i < key.f0.len; ++i) { slot = (3 * slot + lookup_read(i, &key.f0.ptr[i])) % 4; lookup_hash(slot); }"],
  .keep 1,
  .change ["        const mk_vec_mk_s6 before = table.f0.data[slot];"]
    ["        const mk_vec_mk_s6 before = lookup_bucket(&table.f0.data[slot]);"],
  .keep 3,
  .change ["            mk_vec_uint8_t k = before.ptr[at].f0.f0;",
      "            if (k.len == key.f0.len && (!k.len || !memcmp(k.ptr, key.f0.ptr, k.len))) break;"]
    ["            mk_vec_uint8_t k = lookup_candidate(at, &before.ptr[at].f0.f0);",
      "            if (lookup_predicate(at, 1, k.len, key.f0.len, k.len == key.f0.len) && (lookup_predicate(at, 2, k.len, key.f0.len, !k.len) || lookup_predicate(at, 3, k.len, key.f0.len, !lookup_compare(k.ptr, key.f0.ptr, k.len)))) break;"],
  .keep 6,
  .change [] ["        lookup_end(slot, c, at, hit, grows, next_cap);"],
  .keep 4,
  .change ["        if (insert) {"]
    ["        header_image('B', &table); /* header observation */"],
  .sample ⟨2, .always, 1, false, "key", .key⟩,
  .sample ⟨2, .always, 2, false, "value", .vector⟩,
  .change [] ["        if (local_guard(1, !!(insert))) {"],
  .keep 2,
  .sample ⟨3, .success, 23, false, "r", .result⟩,
  .change ["            if (!error) old = r.u.v0.f0;"]
    ["            if (local_guard(8, !!(!error))) old = r.u.v0.f0;"],
  .keep 3,
  .sample ⟨2, .previous, 24, false, "old", .value⟩,
  .keep 1,
  .change [] ["        header_image('E', &table); /* header observation */"],
  .keep 6,
  .change ["        if (!insert) {"]
    ["        if (local_guard(10, !!(!insert))) {"],
  .keep 6,
  .change ["        if (hit) {"]
    ["        if (local_guard(11, !!(hit))) {"],
  .keep 42,
  .change [] ["    output_finish();"],
  .keep 2]

def sampleAt : Edit → Option LocalCSample.Site
  | .sample s => some s
  | _ => none

def samples : List LocalCSample.Site := (program ++ driver).filterMap sampleAt

theorem rendered {s : LocalCSample.Site} {edits : List Edit} {input output : File}
    (seen : s ∈ edits.filterMap sampleAt) (ok : Fits edits input output) :
    LocalCSample.statement s ∈ output := by
  have member : ∀ es : List Edit, s ∈ es.filterMap sampleAt → ∀ a : File,
      LocalCSample.statement s ∈ (rebuild es a).2 := by
    intro es
    induction es with
    | nil => simp
    | cons e es ih =>
      intro hit a
      rw [rebuild, List.mem_append]
      obtain ⟨item, h, which⟩ := List.mem_filterMap.mp hit
      rcases List.mem_cons.mp h with rfl | tail
      · left
        cases item <;> simp [sampleAt] at which
        subst s
        simp [render]
      · exact .inr (ih (List.mem_filterMap.mpr ⟨item, tail, which⟩) _)
  have actual := member edits seen input
  rw [ok.2] at actual
  exact actual

theorem locations {s : LocalCSample.Site} {a b c d : File} (site : s ∈ samples)
    (one : Fits program a b) (two : Fits driver c d) :
    LocalCSample.statement s ∈ b ∨ LocalCSample.statement s ∈ d := by
  rw [samples, List.filterMap_append, List.mem_append] at site
  exact site.imp (fun h => rendered h one) (fun h => rendered h two)

def wellFormed (s : LocalCSample.Site) : Bool :=
  decide (s.id < 2^32) && (!s.pointer || decide (LocalCSample.offset s.shape = 0)) &&
    (!decide (s.gate = .row) || s.pointer)

theorem inventory :
    samples.length = 42 ∧ (samples.filter (·.pointer)).length = 4 ∧
    (samples.filter (fun s => LocalCSample.width s.shape == 48)).length = 12 ∧
    (samples.filter (fun s => LocalCSample.offset s.shape != 0)).length = 7 ∧
    samples.all wellFormed = true := by decide +kernel

open LocalCImages LocalCSample in
theorem reached {s : LocalCSample.Site} (site : s ∈ samples)
    (v : LocalCFrame.Visible) (p : LocalCEvaluation.Policy) (f : LocalCEvaluation.Files)
    {m : LocalCFrame.Memory} {c : LocalCTransferLog.Clock} {test : Bool} {slot : Nat}
    (live : enabled s c test = true → CanOpen c ∧ c.row ≤ 35 ∧ Live s m slot) :
    Certified v p m f (execute s c test slot) (result s p m f c test slot) := by
  have valid := List.all_eq_true.mp inventory.2.2.2.2 s site
  simp only [wellFormed, Bool.and_eq_true, decide_eq_true_eq] at valid
  cases h : enabled s c test with
  | false => exact skipped v p f h
  | true =>
    obtain ⟨clock, row, obj⟩ := live h
    exact active v p f valid.1.1 clock row h obj

run_cmd do
  checkNativeProofAxioms ``rendered
  checkNativeProofAxioms ``locations
  checkNativeProofAxioms ``inventory
  checkNativeProofAxioms ``reached

end NativeProof.LocalCSplice
