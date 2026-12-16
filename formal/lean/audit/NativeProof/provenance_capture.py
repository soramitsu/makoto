"""Replay the direct table with allocation serials carried inside test descriptors."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

import arena_capture
from retry_c import exact, require
import table_cases_c
from wide_reserve import PROCESS

HERE = Path(__file__).resolve().parent
# One complete execution of the pinned direct-table cases, for each allocator.
COVERAGE = {"key byte reads": 136, "bucket probes": 56, "appends": 10, "entries copied on growth": 7,
            "replacements": 6, "removals": 10, "entries shifted": 6}


def edits(source, changes):
    for old, new in changes:
        require(source.count(old) == 1, f"review provenance instrumentation at {old!r}")
        source = source.replace(old, new)
    return source


def key_reads(rows, owners):
    """Predict mk_fn33 operands from the pre-call buckets and current query."""
    contents = identities = [[], [], [], []]
    for n, (row, call) in enumerate(zip(rows, owners["calls"], strict=True), 1):
        key, query = row["key"], call["key"]
        slot = 0
        for j, byte in enumerate(key):
            yield n, query, j
            slot = (3 * slot + byte) % 4
        for (stored, _), (owner, _) in zip(contents[slot], identities[slot], strict=True):
            if len(stored) != len(key):
                continue
            # mk_fn26 calls mk_fn33 twice in separate statements.
            for j, byte in enumerate(stored):
                yield n, owner, j
                yield n, query, j
                if byte != key[j]:
                    break
            else:
                break  # first match, including the empty key
        contents, identities = row["buckets"], call["buckets"]


def instrument(source):
    # The vector pointer, capacity, offsets and strides stay unchanged.
    # Normal struct assignment and byte moves now transport a serial too.
    for item in ("uint8_t", "mk_s6"):
        old = f"typedef struct {{ {item} *ptr; uint64_t len; uint64_t cap; }} mk_vec_{item};"
        source = edits(source, [(old, old.replace("uint64_t len;", "uint32_t len, origin;"))])

    def before(line, hook):
        return line, hook + "\n" + line

    def after(line, hook):
        return line, line + "\n" + hook

    pre, mark, direct = source.partition("static mk_s4 mk_fn21(void) {")
    require(mark, "missing table implementation")
    pre = edits(pre, [
        before("static inline void *mk_heap_alloc(", '#include "provenance_observe.c"'),
        before("        memcpy(q, p,", "        before_copy(q, p, old_size, new_size);"),
        before("        free(p);", "        after_copy(q, old_size);"),
        after("static void mk_drop_mk_vec_uint8_t(mk_vec_uint8_t *x) {", "    dropping_payload(x);"),
        after("static void mk_drop_mk_vec_mk_s6(mk_vec_mk_s6 *x) {", '    shadow_bucket(*x, "bucket drop");'),
        before("    if (x->cap) mk_heap_free(x->ptr, x->cap * sizeof(mk_s6)", "    releasing = x->origin;"),
    ])
    direct = edits(direct, [
        before("    v3 = mk_fn25(&(v1));", "    incoming_key(&v1.f0);"),
        ("        v12 = mk_fn33(&((*v0)), v10);", "        v12 = mk_fn33(stored_key(v0, v1), v10);"),
        before("        v10 = mk_fn26(&((*v0).ptr[v9].f0)", """        shadow_bucket(*v0, "probe");
        CHECK(v9 < v0->len);
        ++probes;"""),
        before("        ((*v0)).ptr = mk_vec_grow(((*v0)).ptr, ((*v0)).len, &((*v0)).cap, "
               "UINT64_C(1), sizeof(mk_s6)", "        before_growth(*v0);"),
        after("sizeof(mk_s6), _Alignof(mk_s6), &ok);", "        after_growth(v0);"),
        before("        ((*v0)).ptr[((*v0)).len] = v1;", """        shadow_entry(v1, "append");
        ++appends;"""),
        before("    v6 = mk_fn30(&((*v0).ptr[v5]), v2);", """    shadow_bucket(*v0, "replace");
    CHECK(v5 < v0->len);"""),
        before("        (*v0).f1 = v1;", "        before_replace(&v1, previous);"),
        after("        (*v0).f1 = v1;", """        shadow_payload(v0->f1, "replacement destination");
        ++replacements;"""),
        before("        mk_s6 removed = ((*v0)).ptr[at];", '        shadow_bucket(*v0, "remove");'),
        before("        memmove(&((*v0)).ptr[at],", "        before_move(*v0, at);"),
        after("        ((*v0)).len -= 1;", """        shadow_entry(removed, "removed entry");
        after_move(*v0, at);"""),
        before("    v3 = (*v0).f0.ptr[v2];", "    key_read(v0->f0, v2);"),
    ])
    return pre + mark + direct


def prepare(directory, work):
    source = (work / "process.c").read_bytes()
    require(sha256(source).hexdigest() == PROCESS, "review C before following pointer origins")
    (directory / "process.c").write_text(instrument(source.decode("utf-8")), encoding="utf-8")
    for name in ("arena_observe.c", "provenance_observe.c"):
        shutil.copyfile(HERE / name, directory / name)

    driver = edits((HERE / "table_cases.c").read_text(encoding="utf-8"), [
        ("    CHECK(size && live < LIMIT);", "    CHECK(size && live < LIMIT && serial < UINT32_MAX);"),
        ("static void checked_release(", "static size_t releasing;\nstatic void checked_release("),
        ("    CHECK(extent == b->size);", "    CHECK(releasing && b->id == releasing);\n    CHECK(extent == b->size);"),
        ("    release(p);", "    release(p);\n    releasing = 0;"),
        ("    CHECK(little(raw + 8) == v.len);", "    CHECK(little(raw + 8) == (v.len | ((uint64_t)v.origin << 32)));"),
        ("    return (mk_vec_uint8_t){b->ptr, n, n};", "    return (mk_vec_uint8_t){b->ptr, n, b->id, n};"),
        ("int main(void) {", "int main(int argc, char **argv) {\n    begin_observation(argc, argv);"),
        ("    return 0;\n}", "    finish_observation(count);\n    return 0;\n}"),
    ])
    (directory / "table_cases.c").write_text(driver, encoding="utf-8")
    # Use the transported tags for the existing owner ledger, independently
    # of the original address observer, which still checks the same run.
    observer = edits((HERE / "payload_observe.c").read_text(encoding="utf-8"), [
        ("(Drop){b->id, inside,", "(Drop){releasing, inside,"),
        ("static size_t owner_of(mk_vec_uint8_t v) {",
         'static size_t owner_of(mk_vec_uint8_t v) {\n    shadow_payload(v, "observed payload");'),
        ("    return b->id;", "    return v.origin;"),
        ("        size_t id = c.cap ? find(c.ptr)->id : 0;",
         '        shadow_bucket(c, "observed bucket");\n        size_t id = c.origin;'),
    ])
    (directory / "payload_observe.c").write_text(observer, encoding="utf-8")


def controls(directory, commands):
    # Each edit must reach its intended serial check before any generic
    # trace comparison or sanitizer report. No invalid pointer is used.
    cases = [
        (8, 8, "key read", 9, "not live"),
        (8, 9, "payload drop", 9, "not live"),  # teardown after call 8
        (10, 10, "copy destination", 9, "not live"),
        (10, 10, "growth result", 13, "not live"),
        (22, 22, "move destination", 26, "wrong base"),
        (16, 16, "replacement destination", 12, "expected empty"),
        (16, 16, "key read", 29, "unexpected owner"),
    ]
    for index, (n, failure_row, site, owner, reason) in enumerate(cases, 1):
        data = "\n".join([str(n), *commands[:n]]) + "\n"
        run = subprocess.run([directory / "observe", str(index)], cwd=directory,
                             input=data, text=True, capture_output=True)
        failure = f"table call {failure_row} at {site}, origin {owner}: {reason}\n"
        require(run.returncode == 1 and run.stderr.endswith(failure),
                f"missed pointer origin control {index}")
    return len(cases)


def coverage(directory):
    path = directory / "counts"
    require(list(map(int, path.read_text().split())) == list(COVERAGE.values()), "changed origin coverage")
    path.unlink()


def check(work: Path, sanitize: bool):
    rows, owners = arena_capture.inputs(work)
    portable = json.loads((work / "arena.json").read_bytes())
    arena_capture.validate(work, portable)
    commands = table_cases_c.inputs(rows).splitlines()[1:]
    with tempfile.TemporaryDirectory(prefix="table-origin-") as tmp:
        directory = Path(tmp)
        prepare(directory, work)
        plan = "".join(f"    {{{n:d}, {owner:d}, {j:d}}},\n" for n, owner, j in key_reads(rows, owners))
        (directory / "key_reads.inc").write_text(plan, encoding="ascii")
        arena_capture.build(directory, sanitize, False)
        arena_capture.observe(directory, rows, owners, commands, len(rows), False)
        coverage(directory)
        arena_capture.build(directory, sanitize, True)
        for n in range(len(rows) + 1):
            raw, base = arena_capture.observe(directory, rows, owners, commands, n, True)
            events = [[[op, i, p - base + arena_capture.STRIDE, size] for op, i, p, size in group]
                      for group in raw["calls"] + raw["cleanup"]]
            require(exact(events, portable["calls"][:n] + [portable["cleanup"][n]]),
                    f"origin instrumentation changed the slab trace at prefix {n}")
        coverage(directory)
        changed = controls(directory, commands)
    mode = "ASan and UBSan" if sanitize else "ordinary C"
    counts = ", ".join(f"{n} {label}" for label, n in COVERAGE.items())
    print(f"Matched allocation IDs for system allocation and {len(rows)+1} arena prefixes "
          f"with {mode}. Each full run checked {counts}. Rejected {changed} altered C origins.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--history", required=True, type=Path, metavar="DIR",
                        help="export produced by kvstore_controls.py --export-history")
    parser.add_argument("--sanitize", action="store_true", help="enable ASan and UBSan")
    args = parser.parse_args()
    check(args.history, args.sanitize)
