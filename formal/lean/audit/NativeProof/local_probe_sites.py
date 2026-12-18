"""Qualify the direct table probes on the C files immediately before compilation."""
import argparse
from collections import Counter
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory

import local_capture
import local_guard_capture
import local_memory_sites as memory
import local_output_sites
from local_memory_sites import checked, checked_write, nodes, ptr
import plain_capture
from retry_c import require


def samples(bodies, reached):
    """Compare the actual address and sizeof operands with the local site table."""
    expected = []
    for fn, _, _, site, expr, _ in local_capture.SITES:
        root, *fields = expr.split(".")
        obj = ("*", root[1:]) if root.startswith("*") else root
        for field in fields:
            obj = (".", obj, field)
        expected.append((fn, ("call", "local_sample", site, ("&", obj), ("sizeof", obj))))
    actual = [(fn, x) for fn in reached for x in nodes(bodies[fn]) if x[:2] == ("call", "local_sample")]
    require(len(actual) == 42 and Counter(actual) == Counter(expected), "wrong local probe operands")
    # Site 3 is shared between the two entry paths. Check the source
    # traversal order within each body, including both arms of a branch.
    order = {"main": [1, 2, 23, 24], "mk_fn22": [3, 4, 17, 18, 19, 20, 21, 22, 5],
             "mk_fn24": [3, *range(29, 39)], "mk_fn28": [7, 8], "mk_fn29": [6],
             "mk_fn30": list(range(10, 15)), "mk_fn31": [9, 15, 16], "mk_fn32": list(range(25, 29)),
             "mk_drop_mk_s6": [39], "mk_drop_mk_s5": [40], "mk_drop_mk_vec_uint8_t": [41]}
    require({fn: [x[2] for caller, x in actual if caller == fn] for fn in order} == order, "local probe order")
    # Erasing a guarded probe would otherwise also erase its condition.
    # The two option payloads require the checked caller tests. Cleanup
    # skips precisely the three drop samples beyond the last direct call.
    protected = []
    for fn in order:
        for block in nodes(bodies[fn]):
            if block[0] != "CompoundStmt":
                continue
            for stmt in block[1:]:
                if stmt[0] == "IfStmt" and stmt[2][:2] == ("call", "local_sample"):
                    require(len(stmt) == 3, "unexpected local alternative")
                    site, guard = stmt[2][2], stmt[1]
                    if site in (23, 24):
                        expected_guard = 7 if site == 23 else 9
                        require(guard[:3] == ("call", "local_guard", expected_guard), "unguarded option sample")
                    else:
                        require(site in (39, 40, 41) and guard == ("<=", "row", ("enum", "ROWS")),
                                "unexpected local condition")
                    protected.append(site)
    require(sorted(protected) == [23, 24, 39, 40, 41], "missing local guard")
    body = bodies["local_sample"]
    sizes = ("||", ("==", "n", 24), ("==", "n", 48))
    require(len(body) == 6 and checked(body[1]) == (
            "&&", ("&&", ("&&", "p", sizes), "row"), ("<=", "row", ("enum", "ROWS")))
            and body[2] == ("call", "transfer_open")
            and body[4:] == (("call", "transfer_hex", "p", "n"), ("call", "transfer_close")),
            "changed local image")
    checked_write(body[3], "transfer_log", "L %zu %zu %u %lu %zu ", "row", "event_count", "site", ptr("p"), "n")


def placement(bodies, reached):
    """Count every occurrence, then check its neighbors in the same statement block."""
    capacity = ("*", "cap")
    length = (".", ("*", "v0"), "len")
    data = (".", ("*", "v0"), "ptr")
    # Each expected header marker follows the operation on the left.
    headers = [
        ("main", ("=", "inside", 1), ("call", "header_image", ord("B"), ("&", "table"))),
        ("main", ("=", "inside", 0), ("call", "header_image", ord("E"), ("&", "table"))),
        ("mk_vec_grow", ("=", capacity, "next"), ("call", "header_word", 0, "cap", capacity, 0)),
        ("mk_fn28", ("+=", length, 1), ("call", "header_word", 2, ("&", length), length, 0)),
        ("mk_fn32", ("-=", length, 1), ("call", "header_word", 3, ("&", length), length, 0))]
    reserve = ("call", "header_word", 1, ("&", data), ptr(data), "ok")
    start = {"mk_fn22": ("call", "plain_begin", "v0", ("&", "v1")),
             "mk_fn24": ("call", "plain_begin", "v0", "v1"),
             "mk_fn25": ("call", "plain_hash", "v0"),
             "mk_fn26": ("call", "plain_compare", "v0", "v1"),
             "mk_fn27": ("call", "plain_bucket", ord("S"), "v0", ptr("v1"))}
    expected = [(fn, call) for fn, _, call in headers] + list(start.items()) + [
        ("mk_fn28", reserve), ("mk_fn27", ("call", "plain_bucket", ord("P"), "v0", "v9")),
        ("mk_fn33", ("call", "plain_load", "v0", "v1", "v2", "v3"))]
    for fn, value in (("mk_fn22", "v6"), ("mk_fn24", "v5")):
        expected.extend([(fn, ("call", "plain_result", value)), (fn, ("call", "transfer_search"))])
    watched = {op[1] for _, op in expected}
    actual = [(fn, x) for fn in reached for x in nodes(bodies[fn]) if x[0] == "call" and x[1] in watched]
    require(Counter(actual) == Counter(expected), "missing or changed header or search probe")
    require(all(bodies[fn][1] == call for fn, call in start.items()), "late search entry")
    for fn, prior, call in headers:
        require(any((prior, call) in zip(block[1:], block[2:]) for block in nodes(bodies[fn])
                    if block[0] == "CompoundStmt"), "delayed header observation")
    for fn, call in actual:
        if call[1] == "plain_result":
            body = bodies[fn]
            i = body.index(call)
            require(body[i-1][:2] == ("=", call[2]) and body[i-1][2][:2] == ("call", "mk_fn27")
                    and body[i+1] == ("call", "transfer_search"), "delayed search result")
        if call == reserve or call[:3] == ("call", "plain_bucket", ord("P")):
            block, = (b for b in nodes(bodies[fn]) if b[0] == "CompoundStmt" and call in b)
            i = block.index(call)
            if call == reserve:
                require(i > 1 and block[i-1][:2] == ("=", data) and block[i-1][2][:2] == ("call", "mk_vec_grow"),
                        "delayed pointer observation")
            else:
                require(i+1 < len(block) and block[i+1][:2] == ("=", "v10")
                        and block[i+1][2][:2] == ("call", "mk_fn26"), "early candidate observation")


def emitters(bodies):
    image, word, result = (bodies[n] for n in ("header_image", "header_word", "transfer_search"))
    opening, closing = ("call", "transfer_open"), ("call", "transfer_close")
    require(len(image) == 5 and image[1] == opening
            and image[3:] == (("call", "transfer_hex", "table", ("sizeof", ("*", "table"))), closing),
            "changed table image")
    require(len(word) == 5 and checked(word[1]) == ("&&", "inside", "field")
            and word[2] == opening and word[4] == closing, "changed header word")
    require(len(result) == 4 and result[1] == opening and result[3] == closing, "changed search completion")
    checked_write(image[2], "transfer_log", "%c %zu %zu %lu ", "phase", "row", "event_count", ptr("table"))
    checked_write(word[3], "transfer_log", "W %zu %zu %u %lu %llu %u",
                  "row", "event_count", "site", ptr("field"), "value", "ok")
    checked_write(result[2], "transfer_log", "S %zu %zu", "row", "event_count")

    def newline(stmt, stream):
        require(checked(stmt) == ("!=", ("call", "output_fputc", 10, stream), ("-", 1)), "changed line ending")

    def close(body, stream):
        require(checked(body[-2]) == ("==", ("call", "output_close", stream), 0)
                and body[-1] == ("=", stream, ("cast", "void *", 0)), "changed close")

    shared = bodies["transfer_close"]
    require(len(shared) == 4, "changed shared log exit")
    newline(shared[1], "transfer_log")
    close(shared, "transfer_log")
    plain = "plain_log"
    begin, query, compare, bucket, end = (bodies["plain_"+n] for n in ("begin", "hash", "compare", "bucket", "result"))
    require(len(begin) == 5 and checked(begin[1]) == ("!", plain)
            and begin[3] == ("call", "plain_site", ord("T")), "changed search start")
    checked_write(begin[4], plain, " %lu %lu\n", ptr("table"), ptr("key"))
    require(query[1:-1] == (("call", "plain_site", ord("Q")), ("call", "plain_key", "key"))
            and compare[1:-1] == (("call", "plain_site", ord("C")), ("call", "plain_key", "stored"),
                                  ("call", "plain_key", "query")), "changed comparison inputs")
    newline(query[-1], plain)
    newline(compare[-1], plain)
    require(len(bucket) == 3 and bucket[1] == ("call", "plain_site", "kind"), "changed bucket marker")
    p, length, cap = ((".", ("*", "bucket"), k) for k in ("ptr", "len", "cap"))
    checked_write(bucket[2], plain, " %lu %lu %llu %llu %llu\n", ptr("bucket"), ptr(p), length, cap, "operand")
    require(len(end) == 5 and end[1] == ("call", "plain_site", ord("E")), "changed search end")
    tag = (".", "result", "tag")
    checked_write(end[2], plain, " %u %llu\n", ("cast", "unsigned int", tag),
                  ("ConditionalOperator", "unsigned long long", tag, (".", "result", "value"), 0))
    close(end, plain)

    lookup = "lookup_log"
    begin, slot, end = (bodies["lookup_"+n] for n in ("begin", "hash", "end"))
    require(len(begin) == 6 and checked(begin[1]) == ("!", lookup) and begin[3:5] == (
            ("call", "lookup_site", ord("Q")), ("call", "lookup_vector", "v")), "changed lookup start")
    newline(begin[-1], lookup)
    require(len(slot) == 2 and len(end) == 6 and end[2] == ("call", "lookup_site", ord("E")),
            "changed lookup result")
    checked_write(slot[1], lookup, " %zu\n", "slot")
    checked_write(end[3], lookup, " %zu %zu %zu %zu %d %d %zu\n", "slot", (".", ("*", "c"), "len"),
                  (".", ("*", "c"), "cap"), "at", "hit", "grows", "next_cap")
    close(end, lookup)


def check(bodies, signatures, reached):
    expected = {
        "local_sample": ("site", "p", "n"), "header_image": ("phase", "table"),
        "header_word": ("site", "field", "value", "ok"), "plain_begin": ("table", "key"),
        "plain_hash": ("key",), "plain_compare": ("stored", "query"),
        "plain_bucket": ("kind", "bucket", "operand"), "plain_result": ("result",),
        "lookup_begin": ("v",), "lookup_hash": ("slot",),
        "lookup_end": ("slot", "c", "at", "hit", "grows", "next_cap")}
    for fn, params in expected.items():
        require(signatures[fn][1] == params, f"wrong probe parameters in {fn}")
    samples(bodies, reached)
    placement(bodies, reached)
    emitters(bodies)


def controls(bodies, signatures, reached):
    """Exercise omissions, duplicates, wrong operands and timing in the normalized trees."""
    def edit(fn, marker, transform):
        body = bodies[fn]
        i, = (i for i, stmt in enumerate(body) if isinstance(stmt, tuple) and stmt[:len(marker)] == marker)
        return bodies | {fn: body[:i]+transform(body[i])+body[i+1:]}

    local = ("call", "local_sample", 3)
    tests = [
        (edit("mk_fn22", local, lambda op: (("IfStmt", ("==", "row", 0), op),)), "unexpected local condition"),
        (edit("mk_drop_mk_s6", ("IfStmt", ("<=", "row", ("enum", "ROWS"))), lambda op: (op[2],)),
         "missing local guard"),
        (edit("mk_fn22", local, lambda _: ()), "wrong local probe operands"),
        (edit("mk_fn22", local, lambda op: (op, op)), "wrong local probe operands"),
        (edit("mk_fn22", local, lambda op: ((*op[:-1], ("sizeof", "v2")),)), "wrong local probe operands"),
        (edit("mk_fn22", ("call", "plain_result"), lambda _: ()), "missing or changed header or search probe"),
        (edit("mk_fn24", ("call", "plain_result"), lambda op: (("BreakStmt",), op)), "delayed search result"),
        (edit("mk_vec_grow", ("call", "header_word"), lambda op: (("BreakStmt",), op)),
         "delayed header observation"),
        (edit("local_sample", ("call", "transfer_hex"), lambda op: ((*op[:-1], 24),)), "changed local image"),
        (edit("plain_compare", ("call", "plain_key", "query"), lambda op: ((*op[:-1], "stored"),)),
         "changed comparison inputs")]
    for changed, reason in tests:
        try:
            check(changed, signatures, reached)
        except ValueError as exc:
            if str(exc) != reason:
                raise
        else:
            raise ValueError(f"accepted control for {reason}")
    return len(tests)


def before_build(history, sanitize):
    """Use the same input files as the build. Keep the reference driver in its own directory."""
    def audit(work, layout):
        def sources():
            return {p.name: p.read_bytes() for p in work.glob("*.c")}

        saved = sources()
        reuse = layout != "System"
        stats = local_output_sites.audit(work, layout, sanitize, readback=True)
        with TemporaryDirectory(prefix="table-probe-original-") as tmp:
            raw = Path(tmp)
            shutil.copyfile(history / "process.c", raw / "process.c")
            for name in ("table_cases.c", "payload_observe.c", "arena_observe.c"):
                shutil.copyfile(memory.HERE / name, raw / name)
            if layout == "Fresh":
                arena = raw / "arena_observe.c"
                arena.write_text(plain_capture.fresh_slots(arena.read_text()))
            original = memory.parse(raw, reuse, sanitize, observed=False)
        measured = memory.parse(work, reuse, sanitize)
        _, _, counts = memory.check(original, measured, reuse, True)
        bodies, signatures, _, _ = measured
        reached, _ = memory.closure(bodies)
        check(bodies, signatures, reached)
        if layout == "System":
            print("Rejected", controls(bodies, signatures, reached), "altered probe trees.", flush=True)
        require(sources() == saved, "C input changed during site checks")
        print(layout, "checked", stats["writes"], "write sites,", counts["loads"],
              "lvalue conversions, 42 local samples, six header and nine search sites before compilation.", flush=True)
    return audit


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--history", required=True, type=Path)
    parser.add_argument("--sanitize", action="store_true")
    args = parser.parse_args()
    local_guard_capture.capture(args.history, args.sanitize, readback=True,
                                before_build=before_build(args.history, args.sanitize))
