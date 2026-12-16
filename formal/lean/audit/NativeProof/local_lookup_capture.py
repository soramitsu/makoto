"""Compare the caller's pre-call lookup with the generated table search."""
import argparse
from pathlib import Path
import re
import shutil

import arena_capture
from retry_c import require

HERE = Path(__file__).resolve().parent
# Fix the entire lookup, including unobserved alternatives of the two
# short circuits. The adjacent statements locate the block independently
# of the expressions being checked, before the observation hooks are added.
LEFT = "        record_inputs(key.f0, insert, value);\n#endif\n\n"
RIGHT = "        request = bucket_id = 0;\n"
PRELUDE = """        size_t slot = 0;
        for (size_t i = 0; i < key.f0.len; ++i) slot = (3 * slot + key.f0.ptr[i]) % 4;
        Chain *c = &owners[slot];
        const mk_vec_mk_s6 before = table.f0.data[slot];
        CHECK(before.len == c->len && before.cap == c->cap);
        size_t at = 0;
        while (at < c->len) {
            mk_vec_uint8_t k = before.ptr[at].f0.f0;
            if (k.len == key.f0.len && (!k.len || !memcmp(k.ptr, key.f0.ptr, k.len))) break;
            ++at;
        }
        int hit = at < c->len;
        int grows = insert && !hit && c->len == c->cap;
        size_t next_cap = grows ? (c->cap ? 2 * c->cap : 1) : c->cap;
        CHECK(next_cap <= MAX_CHAIN);
"""
HASH = "slot = (3 * slot + key.f0.ptr[i]) % 4;"
START = "        size_t slot = 0;"
END = "        CHECK(next_cap <= MAX_CHAIN);"
SITES = (
    ("int main(void) {", '#include "local_lookup_observe.c"\nint main(void) {'),
    (START, "        lookup_begin(&key.f0);\n" + START),
    (HASH, "{ " + HASH.replace("key.f0.ptr[i]", "lookup_read(i, &key.f0.ptr[i])") + " lookup_hash(slot); }"),
    ("before = table.f0.data[slot];", "before = lookup_bucket(&table.f0.data[slot]);"),
    ("k = before.ptr[at].f0.f0;", "k = lookup_candidate(at, &before.ptr[at].f0.f0);"),
    ("!memcmp(k.ptr, key.f0.ptr, k.len)", "!lookup_compare(k.ptr, key.f0.ptr, k.len)"),
    (END, END + "\n        lookup_end(slot, c, at, hit, grows, next_cap);"),
)


def check_source(fixture):
    require(fixture.count(LEFT) == fixture.count(RIGHT) == 1, "ambiguous lookup boundaries")
    require(LEFT + PRELUDE + RIGHT in fixture, "changed caller lookup")


def source_controls(fixture):
    check_source(fixture)
    changes = [
        ("slot = 0", "slot = 1"),
        ("i < key.f0.len", "i <= key.f0.len"),
        ("++i", "i += 2"),
        ("3 * slot", "2 * slot"),
        ("% 4", "% 3"),
        ("&owners[slot]", "&owners[0]"),
        ("table.f0.data[slot]", "table.f0.data[0]"),
        ("c->len && before.cap", "c->len || before.cap"),
        ("at = 0", "at = 1"),
        ("while (at < c->len)", "while (at < c->cap)"),
        ("before.ptr[at]", "before.ptr[0]"),
        ("k.len == key.f0.len &&", "k.len == key.f0.len ||"),
        ("!k.len ||", "!k.len &&"),
        ("!memcmp(k.ptr, key.f0.ptr", "memcmp(k.ptr, key.f0.ptr"),
        ("key.f0.ptr, k.len)", "key.f0.ptr, 1)"),
        ("break;", "++at;"),
        ("++at;", "at += 2;"),
        ("int hit = at <", "int hit = at <="),
        ("insert && !hit", "insert && hit"),
        ("!hit && c->len", "!hit || c->len"),
        ("c->len == c->cap", "c->len != c->cap"),
        ("grows ?", "!grows ?"),
        ("2 * c->cap", "3 * c->cap"),
        (": 1) : c->cap", ": 2) : c->cap"),
        ("next_cap <= MAX_CHAIN", "next_cap < MAX_CHAIN"),
    ]
    for old, new in changes:
        require(PRELUDE.count(old) == 1 and old != new, "review lookup source control")
        altered = fixture.replace(LEFT + PRELUDE, LEFT + PRELUDE.replace(old, new))
        try:
            check_source(altered)
        except ValueError as exc:
            if str(exc) != "changed caller lookup":
                raise
        else:
            raise ValueError("accepted altered caller lookup")
    return len(changes)


def prepare(directory, fixture):
    require("lookup_" not in fixture, "duplicate lookup observer")
    check_source(fixture)
    text = fixture
    for original, hook in SITES:
        require(text.count(original) == 1, "missing or repeated lookup site")
        text = text.replace(original, hook)
    erased = text
    for original, hook in reversed(SITES):
        require(erased.count(hook) == 1, "ambiguous lookup observer")
        erased = erased.replace(hook, original)
    require(erased == fixture, "lookup observer changed original statements")
    shutil.copyfile(HERE / "local_lookup_observe.c", directory / "local_lookup_observe.c")
    return text


def parse(lines):
    sites = []
    widths = {"Q": 6, "H": 6, "B": 6, "C": 6, "E": 9}
    for line in lines:
        tag, *args = line.split(" ")
        require(all(re.fullmatch(r"0|[1-9][0-9]{0,19}", s) and int(s) < 2**64 for s in args),
                "bad lookup integer")
        fields = list(map(int, args))
        if tag == "K":
            require(7 <= len(fields) <= 15 and len(fields) == 7+fields[5] and
                    all(b < 256 for b in fields[7:]), "bad lookup candidate")
        else:
            require(len(fields) == widths.get(tag), "bad lookup record")
        sites.append([tag, *fields])
    return sites


def decode(rows, record, sites):
    stream = iter(sites)
    trace = []
    old = [[], [], [], []]
    for n, row in enumerate(rows, 1):
        j = n-1
        key = row["key"]
        tick = record["headers"][j][1]

        def take(tag):
            item = next(stream, None)
            require(item and item[:3] == [tag, n, tick], f"wrong lookup order at call {n}")
            return item[3:]

        # Insert passes a copy. Check the caller's object address at local
        # site 1 and the payload pointer against the generated query.
        query = take("Q")
        require(query == [record["locals"][j][0][3], *record["queries"][j][1:]],
                f"wrong caller query at call {n}")
        hashes, candidates = [], []
        slot = 0
        for i, byte in enumerate(key):
            offset, ptr, actual, after = take("H")
            require((offset, ptr, actual, after) == (i, query[1]+i, byte, (3*slot+byte) % 4),
                    f"wrong caller hash at call {n}")
            hashes.append((actual, after))
            slot = after
        bucket = take("B")
        require(bucket == record["searches"][j] and bucket[0] == record["tables"][j]+24*slot,
                f"wrong caller bucket at call {n}")
        length, cap = bucket[2:]
        chain = old[slot]
        require(length == len(chain), "wrong caller extent")
        at = 0
        probes = record["probes"][j]
        while at < length:
            require(at < len(probes), f"missing generated probe at call {n}")
            probe = probes[at]
            index, addr, ptr, size, limit, *stored = take("K")
            require([index, addr, ptr, size, limit] == probe[3:] and index == at and
                    stored == chain[at][0], f"wrong candidate at call {n}")
            comparison = 0
            if size == len(key) and size:
                left, right, width, comparison = take("C")
                require((left, right, width, comparison) == (ptr, query[1], size, 2 if stored == key else 1),
                        f"wrong comparison at call {n}")
            candidates.append((index, stored, comparison))
            if stored == key:
                break
            at += 1
        require(len(candidates) == len(probes), f"extra generated probe at call {n}")
        hit = at < length
        require((at if hit else None) == record["results"][j], f"wrong generated index at call {n}")
        grows = row["op"] == "insert" and not hit and length == cap
        expected = [slot, length, cap, at, int(hit), int(grows), (2*cap or 1) if grows else cap]
        result = take("E")
        require(result == expected, f"wrong caller result at call {n}")
        trace.append((hashes, candidates, *result))
        old = row["buckets"]
    require(next(stream, None) is None, "extra lookup observations")
    return trace


def controls(rows, record, sites):
    def position(tag, n, offset=0):
        return [i for i, site in enumerate(sites) if site[:2] == [tag, n]][offset]

    # On row 16 the query and stored key contain exactly the same byte.
    # Require the actual operand addresses in the correct order.
    q, h, b, c = (position(tag, 16) for tag in "QHBC")
    k = position("K", 18, 2)
    left, right = sites[c][3:5]
    require(left != right and sites[c][5:] == [1, 2], "missing comparison control")
    edits = [
        ((q, 3), 0, "wrong caller query at call 16"),
        ((q, 4), left, "wrong caller query at call 16"),
        ((h, 2), 0, "wrong lookup order at call 16"),
        ((h, 3), 1, "wrong caller hash at call 16"),
        ((h, 4), left, "wrong caller hash at call 16"),
        ((h, 5), 101, "wrong caller hash at call 16"),  # same slot
        ((h, 6), 2, "wrong caller hash at call 16"),
        ((b, 3), sites[b][3]+24, "wrong caller bucket at call 16"),
        ((b, 4), 0, "wrong caller bucket at call 16"),
        ((b, 5), 4, "wrong caller bucket at call 16"),
        ((b, 6), 5, "wrong caller bucket at call 16"),
        ((k, 3), 1, "wrong candidate at call 18"),
        ((k, 4), sites[k][4]-48, "wrong candidate at call 18"),
        ((k, 5), 0, "wrong candidate at call 18"),
        ((k, 7), 4, "wrong candidate at call 18"),
        ((k, 9), 1, "wrong candidate at call 18"),  # embedded zero
        ((c, 3), right, "wrong comparison at call 16"),
        ((c, 4), left, "wrong comparison at call 16"),
        ((position("C", 18), 5), 1, "wrong comparison at call 18"),
        ((c, 6), 1, "wrong comparison at call 16"),
        ((position("E", 21), 6), 0, "wrong caller result at call 21"),  # miss stops at 5
        ((position("E", 16), 7), 0, "wrong caller result at call 16"),
        ((position("E", 13), 8), 1, "wrong caller result at call 13"),  # spare capacity
        ((position("E", 10), 9), 1, "wrong caller result at call 10"),
    ]
    count = arena_capture.reject_edits(sites, edits, lambda changed: decode(rows, record, changed))

    # A genuine empty match skips memcmp. Likewise, the first candidate
    # on row 11 fails the length test before comparing any bytes.
    empty, different = position("E", 4), position("K", 11, 1)
    for i, remove, add, n in (
            (empty, 0, [["C", 4, sites[empty][2], 0, 0, 0, 2]], 4),
            (different, 0, [["C", 11, sites[different][2], left, right, 1, 1]], 11),
            (c, 1, [], 16), (c, 0, [sites[c]], 16), (k, 1, [], 18)):
        try:
            decode(rows, record, sites[:i]+add+sites[i+remove:])
        except ValueError as exc:
            if str(exc) != f"wrong lookup order at call {n}":
                raise
            count += 1
        else:
            raise ValueError(f"accepted altered lookup order at call {n}")
    return count


def comparisons(sites):
    rows = [[] for _ in range(35)]
    for tag, n, _, *fields in sites:
        if tag == "C":
            require(1 <= n <= 35, "invalid comparison row")
            rows[n-1].append(tuple(fields))
    return rows


def attach(lines, rows, record):
    sites = parse(lines)
    trace = decode(rows, record, sites)
    for result, guards in zip(trace, record["guards"], strict=True):
        require(guards[-1] == (11, result[6]), "caller hit disagrees with guard")
    # Keep the raw ordered memcmp operands in this process only. The
    # Lean verifier checks these against its own generated search frames.
    record["comparisons"] = comparisons(sites)
    record["lookup_rejections"] = controls(rows, record, sites)
    record["lookup"] = trace
    return trace


if __name__ == "__main__":
    import local_guard_capture
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--history", type=Path, required=True)
    args = parser.parse_args()
    rejected = source_controls((HERE / "table_cases.c").read_text(encoding="ascii"))
    print(f"Rejected {rejected} changes in the direct caller's lookup source.", flush=True)
    for sanitize in (False, True):
        records = local_guard_capture.capture(args.history, sanitize)
        for record in records.values():
            trace = record["lookup"]
            hashes = sum(len(step[0]) for step in trace)
            entries = [c for step in trace for c in step[1]]
            counts = [sum(c[2] == code for c in entries) for code in range(3)]
            require((len(trace), hashes, counts) == (35, 46, [18, 24, 14]), "wrong caller lookup coverage")
            require(record["lookup_rejections"] == 29, "missing caller lookup controls")
        mode = "ASan and UBSan" if sanitize else "ordinary C"
        print(f"Checked 35 caller lookups, 46 hash steps, 56 candidates and 38 memcmp calls per layout "
              f"with {mode}. Rejected 29 changed lookup logs per layout.", flush=True)
