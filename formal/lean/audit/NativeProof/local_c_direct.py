"""Recheck the direct C productions without running or importing the C simulator.

The history contributes process.c and earlier Lean sources. The only live
inputs to the source theorems are the files read by cSource% in Lean.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from graphlib import TopologicalSorter
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from linked_goals import prove_module
from local_memory_sites import prepare_sources

HERE = Path(__file__).resolve().parent
MODULES = (
    "LocalCTest", "LocalCTestOrder", "LocalCTestCondition", "LocalCTestSafety",
    "LocalCTestLookup", "LocalCTestSites", "LocalCTestSpelling", "LocalCTestCases",
    "LocalCMove", "LocalCMoveSites", "LocalCCalloc", "LocalCMoveArgs", "LocalCMoveCall",
    "LocalCPrint", "LocalCTransferLog", "LocalCHex", "LocalCSource", "LocalCGrammar",
    "LocalCTransferCall", "LocalCGrowRequest", "LocalCTransferPlan", "LocalCInterleave",
    "LocalCImages", "LocalCStored", "LocalCSample", "LocalCSplice", "LocalCGuardLog",
    "LocalCTestSample", "LocalCTestRetained",
    "LocalCLookupIO", "LocalCAggregate", "LocalCCandidateFields", "LocalCDecision",
    "LocalCBucketArgs", "LocalCBucket", "LocalCBucketInit", "LocalCBucketCheck", "LocalCBucketEnd",
    "LocalCCandidate", "LocalCCandidateCaller", "LocalCCandidateControls", "LocalCCandidateOutput",
    "LocalCHashMemory", "LocalCHashState", "LocalCHashReads", "LocalCHashOrder",
    "LocalCHashControl", "LocalCHashLoop",
    "LocalCCandidateUnique", "LocalCScanState", "LocalCHashQuery", "LocalCHashOwners",
    "LocalCHashBucket", "LocalCHashProjection", "LocalCBucketSlots", "LocalCBucketValues",
    "LocalCBucketFinish", "LocalCBucketExit", "LocalCLookupEntry", "LocalCLookupFinish",
    "LocalCTableInitBytes", "LocalCTableInitArray", "LocalCTableInit",
    "LocalCEntryLayout", "LocalCEntryTable", "LocalCEntryFrame", "LocalCEntryZero",
    "LocalCInputWrite", "LocalCInputData", "LocalCInputHeader", "LocalCInputObject", "LocalCInput",
    "LocalCRecordInput", "LocalCRecordFind", "LocalCRecordPrint", "LocalCRecord",
    "LocalCPrepare", "LocalCPrepareWrite", "LocalCPrepareCapture", "LocalCPrepareFresh",
    "LocalCPrepareRead", "LocalCPrepareCaller", "LocalCPrepareInitial", "LocalCPreparePair",
    "LocalCPrepareEntry", "LocalCPrepareReport", "LocalCPrepareControls",
    "LocalCEntryWrites", "LocalCEntryAppend", "LocalCEntryFirst",
    "LocalCExitHash", "LocalCExitScan",
    "LocalCDispatchBytes", "LocalCDispatchLoop", "LocalCDispatch", "LocalCDispatchTable",
    "LocalCGrantEvent", "LocalCGrantFresh", "LocalCGrant", "LocalCGrantControls",
    "LocalCAppendInputs", "LocalCAppendCall", "LocalCGrantCarry", "LocalCAppendPersist",
    "LocalCAppendGrow", "LocalCAppendInsert", "LocalCAppendChecks", "LocalCAppendReturned",
    "LocalCCommitIDs", "LocalCCommitFields", "LocalCCommit", "LocalCAppendRollback",
    "LocalCReplyPrint", "LocalCReply", "LocalCAppendOutcome", "LocalCAppendOwners",
    "LocalCAppendRegistry", "LocalCAppendReadable", "LocalCAppendImages",
    "LocalCAppendGuard", "LocalCAppendObserve",
    "LocalCArenaCapture", "LocalCReadyBlock", "LocalCFreeCount", "LocalCFree", "LocalCReleaseFind",
    "LocalCReleaseDrop", "LocalCReleaseEvent", "LocalCRelease", "LocalCErrorReply",
    "LocalCCleanupFacts", "LocalCCleanupBind", "LocalCCleanupPaired", "LocalCCleanupVector",
    "LocalCCleanupStep", "LocalCCleanupMove", "LocalCCleanupDrop", "LocalCCleanupGates",
    "LocalCCleanupPair", "LocalCCleanupOutcome", "LocalCCleanupReturn", "LocalCCleanupFinish",
    "LocalCArenaJournal", "LocalCSnapshotBytes", "LocalCSnapshotStream", "LocalCSnapshotSilent",
    "LocalCSnapshotIO", "LocalCSnapshotRead", "LocalCRecordTailPrint", "LocalCReleaseIdsTrace",
    "LocalCRecordTailRead", "LocalCRecordTail", "LocalCReleaseIdsJournal", "LocalCReleaseIdsScan",
    "LocalCReleaseIdsFilter", "LocalCReleaseIds", "LocalCSnapshotPrint", "LocalCSnapshot",
    "LocalCSnapshotOutput", "LocalCSnapshotReply", "LocalCSnapshotCleanup", "LocalCSnapshotInputIDs",
    "LocalCSnapshotInputs", "LocalCArenaPrint", "LocalCArenaLoop", "LocalCSnapshotInitial",
    "LocalCSnapshotStep", "LocalCSnapshotState", "LocalCSnapshotCalls", "LocalCSnapshotFinish",
    "LocalCSnapshotRow", "LocalCSnapshotCounts", "LocalCRowGuard", "LocalCRowState", "LocalCRowStart",
    "LocalCVacantFrame", "LocalCVacantDrop", "LocalCRegrantState", "LocalCRegrantCapture",
    "LocalCRegrantEnroll", "LocalCRegrant", "LocalCRegrantAccess", "LocalCRegrantSteps",
    "LocalCRegrantTrace", "LocalCReuseObject", "LocalCReuseCopy", "LocalCReuseFill",
    "LocalCReuseRead", "LocalCReuseValue", "LocalCReuseFrame", "LocalCReuseSlots",
    "LocalCReuseIdentity", "LocalCReusePair", "LocalCReuseLookupState", "LocalCReuseReady",
    "LocalCReuseOverlap", "LocalCReuseUnused", "LocalCReuseRecordFind", "LocalCReuseRecordPrint",
    "LocalCReuseRecord", "LocalCReuseTraceData", "LocalCReuseTrace", "LocalCReuseCounts",
    "LocalCSecondSetup", "LocalCSecondDispatch", "LocalCSecondImages", "LocalCSecondObserve",
    "LocalCSecondGrantRequest", "LocalCSecondGrantCapture", "LocalCSecondGrantFresh",
    "LocalCSecondGrant", "LocalCSecondGrantPush", "LocalCSecondInsert",
    "LocalCSecondCommitIDs", "LocalCSecondCommit", "LocalCSecondCommitSettled",
    "LocalCSecondCommitSlots", "LocalCSecondCommitFind", "LocalCSecondCommitOwnership",
    "LocalCSecondPost", "LocalCSecondPostTable", "LocalCSecondReturn", "LocalCSecondReply",
    "LocalCSecondSuccess", "LocalCSecondRelease", "LocalCSecondDropState", "LocalCSecondStep",
    "LocalCSecondBind", "LocalCSecondDrop", "LocalCSecondMove", "LocalCSecondGates",
    "LocalCSecondPair", "LocalCSecondFailureReturn", "LocalCSecondFailureTrace",
    "LocalCSecondFailed", "LocalCSecondRefusal", "LocalCSecondFailureSnapshot",
    "LocalCSecondRemoveHash", "LocalCSecondRemoveCall", "LocalCSecondRemoveReturn",
    "LocalCSecondRemoveClaim", "LocalCSecondRemoveQuery", "LocalCSecondRemoveRelease",
    "LocalCSecondRemoveDrop", "LocalCSecondRemoveResult", "LocalCSecondRemoveCleanup",
    "LocalCSecondRemoveReply", "LocalCSecondRemove", "LocalCSecondRemoveSnapshot",
    "LocalCSecondChoice", "LocalCSecondInventory",
)
LIVE = ("LocalCDirect", "LocalCDirectTests", "LocalCDirectSplice", "LocalCDirectTypes",
        "LocalCDirectProof", "LocalCDirectLookup", "LocalCDirectHeader", "LocalCDirectLayout",
        "LocalCDirectSearchText", "LocalCDirectDecision", "LocalCDirectSearch",
        "LocalCDirectScan", "LocalCDirectBlock", "LocalCDirectExample", "LocalCDirectExact",
        "LocalCDirectInputText", "LocalCDirectEnter", "LocalCDirectEnterFirst",
        "LocalCDirectEnterAgain", "LocalCDirectEnterCases", "LocalCDirectEnterSeed",
        "LocalCDirectEnterTable", "LocalCDirectEnterMiss", "LocalCDirectAppendText",
        "LocalCExit", "LocalCDirectAppendHandoff", "LocalCDirectAppend",
        "LocalCDirectAppendRefused", "LocalCDirectAppendCases", "LocalCDirectCleanupText",
        "LocalCReadyPair", "LocalCReady", "LocalCDirectCleanup", "LocalCDirectCleanupCases",
        "LocalCDirectSnapshotText", "LocalCDirectSnapshotInputs", "LocalCDirectSnapshotLine",
        "LocalCDirectSnapshot", "LocalCDirectRowCountStart", "LocalCDirectRowCount",
        "LocalCDirectRow", "LocalCDirectRowCases", "LocalCVacantInput", "LocalCVacant",
        "LocalCDirectReuseStart", "LocalCDirectReuseEntry", "LocalCDirectReuseLookup",
        "LocalCDirectReuseReport", "LocalCDirectReuse", "LocalCDirectReuseIff",
        "LocalCDirectReuseCases", "LocalCDirectReuseEvents", "LocalCDirectReuseTrace",
        "LocalCSecondRemoveText", "LocalCDirectSecondEntry", "LocalCDirectSecond",
        "LocalCDirectSecondIff", "LocalCDirectSecondCases", "LocalCDirectSecondIDs",
        "LocalCDirectSecondEvery")
CC = ["cc", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror",
      "-DCAPTURE_PAYLOADS", "-DCAPTURE_ARENA", "-DCAPTURE_ARENA_FIELDS", "-fsyntax-only"]
STRICT = ["lean", "-DwarningAsError=true", "-DautoImplicit=false",
          "-Dlinter.unusedVariables=false", "-DmaxRecDepth=4096"]


def template(name):
    return (HERE / (name + ".lean.inc")).read_text(encoding="utf-8")


def build(directory, history, env, jobs):
    """Build the transitive dependencies from source, ignoring installed project objects."""
    sources = {}
    order = TopologicalSorter()

    def stage(name):
        if name in sources:
            return
        if name in MODULES:
            text = template(name)
            deps = {"Makoto.V2", "Makoto.Proof.Seq", "audit.NativeProof.AxiomCheck"}
        else:
            path = (HERE.parents[1] if "." in name else history) / (name.replace(".", "/") + ".lean")
            text = path.read_text(encoding="utf-8")
            deps = set()
        sources[name] = text
        deps.update(dep for dep in re.findall(r"^import ([.\w]+)", text, re.M)
                    if dep.split(".")[0] not in ("Lean", "Init", "Std"))
        order.add(name, *sorted(deps))
        for dep in sorted(deps):
            stage(dep)

    for module in MODULES:
        stage(module)

    def check(name):
        if name in MODULES:
            prove_module(directory, name, "", sources[name], env)
        else:
            path = Path(name.replace(".", "/") + ".lean")
            (directory / path).parent.mkdir(parents=True, exist_ok=True)
            (directory / path).write_text(sources[name], encoding="utf-8")
            flags = STRICT[:2] if name.startswith("Makoto.") else STRICT
            subprocess.run([*flags, "-o", path.with_suffix(".olean"), path],
                           cwd=directory, env=env, check=True)
            subprocess.run(["leanchecker", name], cwd=directory, env=env, check=True)
        print("Checked", name, flush=True)

    order.prepare()
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        pending = {}
        while order.is_active():
            for name in order.get_ready():
                pending[pool.submit(check, name)] = name
            ready, _ = wait(pending, return_when=FIRST_COMPLETED)
            for task in ready:
                task.result()
                order.done(pending.pop(task))
    print(f"Rebuilt {len(sources)} modules from source.", flush=True)


def stage_c(directory, history):
    plain, observed = prepare_sources(directory, history, readback=True)
    plain = plain.rename(directory / "plain")
    for path in (plain, observed):
        subprocess.run([*CC, "table_cases.c"], cwd=path, check=True)
    (directory / "layouts").mkdir()


def prepend(directory, env):
    return dict(env, LEAN_PATH=os.pathsep.join([str(directory), env["LEAN_PATH"]]))


def check(history, env, controls=False):
    with tempfile.TemporaryDirectory(prefix="direct-c-") as tmp:
        directory = Path(tmp)
        stage_c(directory, history)
        local = prepend(directory, env)
        for name in LIVE:
            prove_module(directory, name, "", template(name), local)
            print(name, "passed Lean and leanchecker.", flush=True)
        subprocess.run([*CC, "-Iobserved", "layouts/table_cases.c"], cwd=directory, check=True)
        print("Checked 42 sample types and sizes, lookup offsets, and input and allocation layouts.", flush=True)
        if controls:
            layout_control(directory)
            source_controls(local)
            mutations(directory, local)


# The altered unit must still compile. Each mutation names the exact source
# theorem that must fail. An import or tool failure is never a rejection.
SEARCH = LIVE.index("LocalCDirectSearchText")
INPUT = LIVE.index("LocalCDirectInputText")
APPEND = LIVE.index("LocalCDirectAppendText")
CLEANUP = LIVE.index("LocalCDirectCleanupText")
SNAPSHOT = LIVE.index("LocalCDirectSnapshotText")
REMOVE = LIVE.index("LocalCSecondRemoveText")
CHANGES = (
    ("observed/transfer_observe.c", "p[i] >> 4", "p[i+1] >> 4", 0, "helper"),
    ("observed/transfer_observe.c", "buf[2*i+1]", "buf[2*i]", 0, "helper"),
    ("observed/transfer_observe.c", ": memmove(dst", ": memcpy(dst", 0, "helper"),
    ("observed/process.c", "transfer_copy(4, (d)", "transfer_copy(0, (d)", 0, "callers"),
    ("plain/process.c", "old_size < new_size ?", "old_size > new_size ?", 0, "callers"),
    ("observed/table_cases.c", "&& (lookup_predicate(at, 2", "|| (lookup_predicate(at, 2", 0, "lookupText"),
    ("observed/process.c", "local_limit(31, v1, ((*v0)).len", "local_limit(31, v1, ((*v0)).cap", 1, "liveSites"),
    ("observed/table_cases.c", "!!(!error && r.u.v0.f0.tag)", "!!(!error || r.u.v0.f0.tag)", 1, "liveSites"),
    ("observed/local_predicate_observe.c", "return truth;", "return !truth;", 1, "helperTests"),
    ("observed/local_lookup_observe.c", '"U %zu %zu %c"', '"V %zu %zu %c"', 1, "helperTests"),
    ("observed/local_lookup_observe.c", "memcmp(left, right, n)", "memcmp(left, left, n)", 1, "helperTests"),
    ("observed/table_cases.c", "local_sample(2, &(value)", "local_sample(1, &(value)", 2, "tableEdits"),
    ("observed/process.c", "    (void)&v1;\n    mk_e9 v4;", "    (void)&v1; (void)v1.f0;\n    mk_e9 v4;",
     2, "processEdits"),
    ("observed/local_lookup_observe.c", "uint8_t byte = *p;", "uint8_t byte = p[1];", SEARCH, "helperSource"),
    ("observed/local_lookup_observe.c", "v->len == v->cap", "v->len <= v->cap", SEARCH, "helperSource"),
    ("observed/local_lookup_observe.c", "lookup_site('Q')", "lookup_site('K')", SEARCH, "helperSource"),
    ("observed/local_lookup_observe.c", "(unsigned)v->ptr[i]", "(unsigned)v->ptr[0]", SEARCH, "helperSource"),
    ("observed/local_lookup_observe.c", "return *v;\n}\n\nstatic int lookup_compare",
     "return v[1];\n}\n\nstatic int lookup_compare", SEARCH, "helperSource"),
    ("observed/local_lookup_observe.c", "c == &owners[slot]", "c == &owners[0]", SEARCH, "helperSource"),
    ("observed/local_lookup_observe.c", "slot, c->len, c->cap, at", "slot, c->cap, c->len, at", SEARCH, "helperSource"),
    ("plain/table_cases.c", "3 * slot + key.f0.ptr[i]", "2 * slot + key.f0.ptr[i]", SEARCH, "callerSource"),
    ("observed/table_cases.c", "lookup_hash(slot)", "lookup_hash(slot + 1)", SEARCH, "callerSource"),
    ("observed/table_cases.c", "lookup_bucket(&table.f0.data[slot])",
     "lookup_bucket(&table.f0.data[0])", SEARCH, "callerSource"),
    ("observed/table_cases.c", "lookup_candidate(at,", "lookup_candidate(at + 1,", SEARCH, "callerSource"),
    ("observed/table_cases.c", "while (at < c->len)", "while (at <= c->len)", SEARCH, "callerSource"),
    ("observed/table_cases.c", "size_t id, len, cap;", "size_t id, cap, len;", SEARCH, "ownerSource"),
    ("plain/table_cases.c", "size_t size, id;", "size_t id, size;", INPUT, "setup"),
    ("observed/table_cases.c", ".id = ++serial};", ".id = serial++};", INPUT, "alloc"),
    ("plain/table_cases.c", "memcpy(b->ptr, b->original, n);",
     "memcpy(b->ptr, b->original, n - 1);", INPUT, "input"),
    ("observed/payload_observe.c", "v.cap == b->size", "v.cap <= b->size", INPUT, "owner"),
    ("plain/arena_observe.c", "b->id, (uintptr_t)b->ptr, b->size",
     "b->size, (uintptr_t)b->ptr, b->id", INPUT, "arena"),
    ("plain/process.c", "v3 = (mk_vec_mk_s6){0};", "v3 = (mk_vec_mk_s6){ .len = 1 };",
     INPUT, "constructor"),
    ("observed/table_cases.c", "value = input(&incoming.value);",
     "value = input(&incoming.key);", INPUT, "firstRow"),
    ("plain/table_cases.c", "c->entries[c->len++] = incoming;",
     "c->entries[c->len] = incoming;", INPUT, "appendTable"),
    ("observed/process.c", "local_limit(28, ((*v0)).len, ((*v0)).cap, !!(((*v0)).len >=",
     "local_limit(28, ((*v0)).len, ((*v0)).cap, !!(((*v0)).len >", INPUT, "appendProcess"),
    ("plain/table_cases.c", "if (refused_at == 1) return NULL;",
     "if (refused_at == 2) return NULL;", APPEND, "allocator"),
    ("observed/table_cases.c", "mk_fn22(&table, key, value)",
     "mk_fn22(&table, key, key.f0)", APPEND, "caller"),
    ("plain/table_cases.c", "c->id = bucket_id;",
     "c->id = incoming.key;", APPEND, "commit"),
    ("observed/process.c", "return calloc(1, size ?", "return calloc(2, size ?", APPEND, "heap"),
    ("plain/process.c", "*cap * size, next * size, align",
     "*cap * size, (next + 1) * size, align", APPEND, "grow"),
    ("observed/process.c", "v15 = (mk_s6){ v1, v2 };",
     "v15 = (mk_s6){ v1, v1.f0 };", APPEND, "dispatch"),
    ("plain/process.c", "v13 = mk_i_udivrem(v12, UINT64_C(4), 1);",
     "v13 = mk_i_udivrem(v12, UINT64_C(4), 0);", APPEND, "hash"),
    ("observed/process.c", "v2 = UINT64_C(0);\n    v3 = ((*v0)).len;\n    v4 = v3;",
     "v2 = UINT64_C(0);\n    v3 = ((*v0)).cap;\n    v4 = v3;", APPEND, "search"),
    ("plain/process.c", "sizeof(mk_s6), _Alignof(mk_s6), &ok)",
     "sizeof(mk_s5), _Alignof(mk_s6), &ok)", APPEND, "append"),
    ("observed/table_cases.c", "local_guard(8, !!(!error))", "local_guard(8, !!(error))",
     APPEND, "caller"),
    ("observed/table_cases.c", "header_image('E', &table)", "header_image('B', &table)",
     APPEND, "caller"),
    ("plain/process.c",
     "static void mk_drop_mk_s6(mk_s6 *x) {\n    mk_drop_mk_s5(&(x->f0));\n    mk_drop_mk_vec_uint8_t(&(x->f1));",
     "static void mk_drop_mk_s6(mk_s6 *x) {\n    mk_drop_mk_vec_uint8_t(&(x->f1));\n    mk_drop_mk_s5(&(x->f0));",
     CLEANUP, "pairDrop"),
    ("observed/process.c", "x->cap * sizeof(uint8_t)", "x->len * sizeof(uint8_t)", CLEANUP, "vectors"),
    ("observed/process.c", "transfer_free(1, p, size, align);",
     "transfer_free(1, p, align, size);", CLEANUP, "heap"),
    ("plain/table_cases.c", "CHECK(i < live);", "CHECK(i <= live);", CLEANUP, "search"),
    ("observed/table_cases.c", "*b = blocks[--live];", "*b = blocks[live--];", CLEANUP, "deallocate"),
    ("plain/table_cases.c", "capture_event('F', b);", "capture_event('A', b);", CLEANUP, "deallocate"),
    ("observed/table_cases.c", "free(ptr);", "(void)ptr;", CLEANUP, "deallocate"),
    ("plain/table_cases.c", "CHECK(extent == b->size);", "CHECK(extent <= b->size);", CLEANUP, "checked"),
    ("observed/payload_observe.c", "(Drop){b->id, inside,", "(Drop){b->size, inside,", CLEANUP, "journal"),
    ("plain/arena_observe.c", "events[event_count++] =", "events[++event_count] =", CLEANUP, "capture"),
    ("observed/table_cases.c", "CHECK(c.len == want->len && c.cap == want->cap);",
     "CHECK(c.len == want->cap && c.cap == want->cap);", SNAPSHOT, "buckets"),
    ("plain/table_cases.c", "(size_t)table->f0.data[i].cap",
     "(size_t)table->f0.data[i].len", SNAPSHOT, "buckets"),
    ("observed/table_cases.c", "CHECK(blocks[i].claimed);",
     "CHECK(!blocks[i].claimed);", SNAPSHOT, "buckets"),
    ("plain/table_cases.c", "        record_snapshot(&table);",
     "        if (live) record_snapshot(&table);", SNAPSHOT, "calls"),
    ("observed/table_cases.c", "        print_fields();",
     "        if (field_count) print_fields();", SNAPSHOT, "calls"),
    ("plain/payload_observe.c", "d.during_call != during_call",
     "d.during_call == during_call", SNAPSHOT, "ids"),
    ("observed/payload_observe.c", "first ? \"\" : \",\", d.id",
     "first ? \",\" : \"\", d.id", SNAPSHOT, "ids"),
    ("plain/payload_observe.c", "drops[j].during_call || drops[j].payload",
     "drops[j].during_call && drops[j].payload", SNAPSHOT, "report"),
    ("observed/payload_observe.c", "    release_ids(1, 1);",
     "    release_ids(0, 1);", SNAPSHOT, "report"),
    ("plain/payload_observe.c", "    ndrops = 0;",
     "    ndrops = 1;", SNAPSHOT, "report"),
    ("observed/payload_observe.c", "size_t id = c.cap ? find(c.ptr)->id : 0;",
     "size_t id = c.cap ? find(c.ptr)->id : 1;", SNAPSHOT, "report"),
    ("plain/arena_observe.c", "e.op, e.id, e.address, e.size",
     "e.op, e.id, e.size, e.address", SNAPSHOT, "events"),
    ("observed/arena_observe.c", "    event_count = 0;",
     "    event_count = 1;", SNAPSHOT, "events"),
    ("plain/arena_observe.c", "i < field_count;",
     "i <= field_count;", SNAPSHOT, "fields"),
    ("observed/arena_observe.c", "    field_count = 0;",
     "    field_count = 1;", SNAPSHOT, "fields"),
    ("plain/table_cases.c", "row <= count; ++row", "row < count; ++row", INPUT, "firstRow"),
    ("observed/table_cases.c", "insert <= 1 && refused_at <= 2",
     "insert <= 1 && refused_at <= 1", INPUT, "firstRow"),
    ("observed/table_cases.c", "static size_t descriptors;",
     "static size_t descriptors = 1;", SNAPSHOT, "descriptors"),
    ("plain/arena_observe.c", "static size_t field_count;",
     "static size_t field_count = 1;", SNAPSHOT, "fields"),
    ("plain/table_cases.c", "Block *b = &blocks[live++];",
     "Block *b = &blocks[serial]; ++live;", INPUT, "alloc"),
    ("observed/table_cases.c", ".id = ++serial};",
     ".id = live}; ++serial;", INPUT, "alloc"),
    ("plain/table_cases.c", "blocks[i].ptr != ptr", "blocks[i].ptr == ptr", INPUT, "alloc"),
    ("observed/table_cases.c", "b->original[i] = (unsigned char)x;",
     "b->original[0] = (unsigned char)x;", INPUT, "input"),
    ("plain/table_cases.c", "*id = b->id;", "*id = live;", INPUT, "input"),
    ("observed/arena_observe.c", "op, b->id, (uintptr_t)b->ptr",
     "op, live, (uintptr_t)b->ptr", INPUT, "arena"),
    ("plain/payload_observe.c", "    return b->id;", "    return b->size;", INPUT, "owner"),
    ("observed/table_cases.c", "record_inputs(key.f0, insert, value);",
     "record_inputs(value, insert, key.f0);", INPUT, "firstRow"),
    ("plain/table_cases.c", "Entry incoming = {0};",
     "Entry incoming = {.value = serial};", INPUT, "firstRow"),
    ("plain/process.c", "v6 = (mk_opt_mk_vec_uint8_t){0};",
     "v6 = (mk_opt_mk_vec_uint8_t){ .tag = 1 };", REMOVE, "dispatch"),
    ("observed/process.c", "local_sample(3, &(*v1), sizeof(*v1))",
     "local_sample(3, &v1, sizeof(v1))", REMOVE, "dispatch"),
    ("observed/process.c", "local_guard(3, !!((v5).tag))",
     "local_guard(3, !((v5).tag))", REMOVE, "dispatch"),
    ("plain/table_cases.c", "!b->claimed && b->id == id",
     "!b->claimed && b->size == id", REMOVE, "query"),
    ("observed/table_cases.c", "memcmp(v.ptr, b->original, v.len)",
     "memcmp(v.ptr, b->original, 1)", REMOVE, "query"),
    ("plain/table_cases.c", "CHECK(!v.len && !v.ptr);",
     "CHECK(!v.len || !v.ptr);", REMOVE, "query"),
    ("observed/table_cases.c", "check_bytes(key.f0, incoming.key);",
     "check_bytes(key.f0, incoming.value);", APPEND, "commit"),
    ("plain/process.c", "if (!grown) return ptr;",
     "if (!grown) { *cap = next; return ptr; }", APPEND, "grow"),
    ("observed/process.c", "mk_drop_mk_s6(&(v1));",
     "mk_drop_mk_s5(&(v1.f0));", APPEND, "append"),
    ("plain/process.c", "v20 = (mk_e8){ .tag = UINT32_C(1)",
     "v20 = (mk_e8){ .tag = UINT32_C(0)", APPEND, "dispatch"),
    ("observed/process.c", "transfer_begin(1, &v1, sizeof(v1));",
     "transfer_begin(1, &v1, sizeof(v1.f0));", APPEND, "append"),
    ("plain/table_cases.c", "c->cap = next_cap;", "c->cap = c->len;", APPEND, "commit"),
)


def rejected(folder, env, module, theorem):
    file = module + ".lean"
    lines = (folder / file).read_text().splitlines()
    start = next(i for i, line in enumerate(lines, 1) if line.startswith("theorem " + theorem + " "))
    end = next(i for i, line in enumerate(lines, 1) if i > start and not line.strip())
    result = subprocess.run([*STRICT, file], cwd=folder, env=env,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    errors = re.findall(re.escape(file) + r":(\d+):\d+: error: ([^\n]+)", result.stdout)
    if result.returncode != 1 or not any(
            start <= int(line) < end and ("mismatch" in msg.lower() or "rfl" in msg)
            for line, msg in errors):
        raise ValueError(f"expected source mismatch in {module}.{theorem}\n{result.stdout[:600]}")


def layout_control(directory):
    """The size/ID swap compiles in the harness but must fail the independent ABI check."""
    unit = (directory / "layouts/table_cases.c").read_text(encoding="ascii")
    old = "size_t size, id;"
    if unit.count(old) != 1:
        raise ValueError("review Block layout control")
    result = subprocess.run([*CC, "-Iobserved", "-x", "c", "-"], cwd=directory,
                            input=unit.replace(old, "size_t id, size;"), text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode != 1 or not any(
            "error:" in line and "static assertion" in line and "registry fields" in line
            for line in result.stdout.splitlines()):
        raise ValueError(f"expected registry offset rejection\\n{result.stdout[:600]}")
    print("Rejected swapped Block size and ID at the registry field assertion.", flush=True)


def source_controls(env):
    """Check input framing, including an empty line across a 64-line chunk boundary."""
    cases = (
        ("missingLF", b"alpha", "missing final newline"),
        ("crlf", b"alpha\r\n", "unexpected C source character"),
        ("interiorZero", b"alpha\x00\n", "unexpected C source character"),
        ("emptyInput", b"", "incomplete C input"),
        ("nonAscii", b"\xc3\xa9\n", "unexpected C source character"),
    )
    with tempfile.TemporaryDirectory(prefix="c-source-") as tmp:
        directory = Path(tmp)
        local = prepend(directory, env)
        lines = ["import LocalCSource", "open NativeProof.LocalCSource"]
        for tag, data, _ in cases:
            (directory / (tag + ".c")).write_bytes(data)
            lines.append(f'def {tag} : File := cSource% "{tag}.c"')
        (directory / "Invalid.lean").write_text("\n".join(lines) + "\n", encoding="ascii")
        result = subprocess.run([*STRICT, "Invalid.lean"], cwd=directory, env=local,
                                capture_output=True, text=True)
        for n, (tag, _, reason) in enumerate(cases, 3):
            if result.returncode != 1 or not any(
                    line.startswith(f"Invalid.lean:{n}:") and reason in line for line in result.stdout.splitlines()):
                raise ValueError(f"expected rejection for {tag}\n{result.stdout[:600]}")
        (directory / "lines.c").write_bytes(b"a\n" * 63 + b"\tline 64   \n\nline 66\n")
        prove_module(directory, "Lines", "", r'''import LocalCSource
open NativeProof.LocalCSource
def lines : File := cSource% "lines.c"
theorem boundary : lines = List.replicate 63 "a" ++ ["\tline 64   ", "", "line 66"] := by rfl
run_cmd do checkNativeProofAxioms ``boundary
''', local)
        print("Rejected five malformed C inputs and preserved whitespace across line 64.", flush=True)


def mutations(directory, env):
    for path, old, new, target, theorem in CHANGES:
        with tempfile.TemporaryDirectory(prefix="changed-c-") as tmp:
            folder = Path(tmp)
            for source in ("plain", "observed"):
                shutil.copytree(directory / source, folder / source)
            unit = folder / path
            text = unit.read_text(encoding="ascii")
            if text.count(old) != 1:
                raise ValueError("review control at " + path + " " + old)
            unit.write_text(text.replace(old, new), encoding="ascii")
            subprocess.run([*CC, "table_cases.c"], cwd=unit.parent, check=True)
            current = prepend(folder, env)
            # Re-elaborate file constants in the changed folder. Never reuse
            # the successful import for a changed original or observed unit.
            if (target not in (0, SEARCH, INPUT, APPEND, CLEANUP, SNAPSHOT, REMOVE)
                    and unit.name in ("process.c", "table_cases.c")):
                prove_module(folder, LIVE[0], "", template(LIVE[0]), current)
            file = LIVE[target] + ".lean"
            shutil.copyfile(directory / file, folder / file)
            rejected(folder, current, LIVE[target], theorem)
            print("Rejected", path, repr(new), "at", theorem, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--history", required=True, type=Path, help="complete exported Lean history")
    parser.add_argument("--controls", action="store_true")
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="direct-imports-") as temp:
        base = Path(temp)
        isolated = dict(os.environ, LEAN_PATH=temp, LEAN_SRC_PATH=temp,
                        ELAN_TOOLCHAIN=(HERE.parents[1] / "lean-toolchain").read_text().strip())
        build(base, args.history, isolated, args.jobs)
        check(args.history, isolated, args.controls)
