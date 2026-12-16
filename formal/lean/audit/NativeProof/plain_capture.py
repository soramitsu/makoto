"""Follow untagged query and bucket pointers through the direct table search."""
import argparse
from hashlib import sha256
from pathlib import Path
import shutil
import tempfile

import arena_capture
from retry_c import require
import table_cases_c
from wide_reserve import PROCESS

HERE = Path(__file__).resolve().parent
MARK = " /* plain observation */"
STRIDE = arena_capture.STRIDE


def insert(source):
    """Only add complete lines. Removing them must recover the pinned C verbatim."""
    require(MARK not in source, "unexpected observer marker")
    before = {
        "static mk_s4 mk_fn21(void) {": '#include "plain_observe.c"',
        "        v10 = mk_fn26(&((*v0).ptr[v9].f0), &((*v1)));": "        plain_bucket('P', v0, v9);",
    }
    after = {
        "static mk_e8 mk_fn22(mk_s4 *restrict v0, mk_s5 v1, mk_vec_uint8_t v2) {": "    plain_begin(v0, &v1);",
        "static mk_opt_mk_vec_uint8_t mk_fn24(mk_s4 *restrict v0, mk_s5 *v1) {": "    plain_begin(v0, v1);",
        "static uint64_t mk_fn25(mk_s5 *v0) {": "    plain_hash(v0);",
        "static uint8_t mk_fn26(mk_s5 *v0, mk_s5 *v1) {": "    plain_compare(v0, v1);",
        "static mk_opt_uint64_t mk_fn27(mk_vec_mk_s6 *v0, mk_s5 *v1) {":
            "    plain_bucket('S', v0, (uintptr_t)v1);",
        "    v3 = (*v0).f0.ptr[v2];": "    plain_load(v0, v1, v2, v3);",
        "    v6 = mk_fn27(&((*v0).f0.data[v5]), &(v1));": "    plain_result(v6);",
        "    v5 = mk_fn27(&((*v0).f0.data[v4]), &((*v1)));": "    plain_result(v5);",
    }
    lines = source.splitlines(keepends=True)
    result = []
    skip = False
    seen = []
    for raw in lines:
        # mk_fn23 is the read-only lookup and shares a search statement
        # with mk_fn24. The direct fixture invokes only insert and remove.
        if raw.startswith("static "):
            skip = raw.startswith("static mk_e8 mk_fn23(")
        key = raw.removesuffix("\n")
        if not skip and key in before:
            seen.append(key)
            result.append(before[key] + MARK + "\n")
        result.append(raw)
        if not skip and key in after:
            seen.append(key)
            result.append(after[key] + MARK + "\n")
    require(sorted(seen) == sorted((*before, *after)), "missing or ambiguous plain search site")
    text = "".join(result)
    restored = "".join(line for line in text.splitlines(keepends=True) if not line.endswith(MARK + "\n"))
    require(restored == source, "plain probes changed generated C")
    return text


def fresh_slots(code):
    # Only the test allocator changes. Consume a new slot for every
    # grant, even if the previous lifetime has already ended. Suppress
    # the lowest-free-slot preamble and verify the placement separately.
    loop = "    size_t i = 0;\n    while (i < LIMIT && slot_owner[i]) ++i;"
    preamble = '    fprintf(stderr, "B %" PRIuPTR " %d\\n", (uintptr_t)arena, ARENA_BYTES);'
    require(code.count(loop) == code.count(preamble) == 1, "review fresh slot allocation")
    return code.replace(loop, "    size_t i = owner - 1;").replace(preamble, "")


def parse(path):
    records = []
    widths = {"T": 2, "Q": 4, "S": 5, "P": 5, "C": 8, "R": 7, "E": 2}
    for line in path.read_text(encoding="ascii").splitlines():
        kind, *parts = line.split(" ")
        require(kind in widths and len(parts) == widths[kind] + 2 and
                all(p.isdigit() and str(int(p)) == p for p in parts), "malformed plain observation")
        records.append([kind, *map(int, parts)])
    return records


def decode(rows, owners, raw, records):
    # Match physical addresses against grants in this process, by
    # logical owner. Never infer an expected owner by searching for
    # an address. Row zero has no preceding entries or bucket storage.
    addresses = {0: (0, 0)}
    contents = identities = [[], [], [], []]
    storage = capacity = [0] * 4
    stream = iter(records)
    output = {k: [] for k in ("queries", "tables", "searches", "probes", "reads", "order", "ticks")}
    for n, (row, call, events) in enumerate(zip(rows, owners["calls"], raw["calls"], strict=True), 1):
        key = row["key"]
        count = int(bool(call["key"])) + int(bool(call["value"]))
        for op, owner, base, size in events[:count]:
            require(op == "A" and owner not in addresses, "wrong input grants")
            addresses[owner] = base, size

        probes, reads, order, ticks = [], [], [], []

        def take(kind):
            site = next(stream, None)
            require(site and site[:2] == [kind, n], f"wrong search order at call {n}")
            require(site[2] == count, f"wrong allocation phase at call {n}")
            if kind in ("Q", "P", "R"):
                ticks.append(site[2])
            if kind in ("P", "R"):
                order.append(int(kind == "R"))
            return site[3:]

        def read(descriptor, j, byte):
            sample = take("R")
            require(sample == descriptor + [j, j, byte], f"wrong key read at call {n}")
            reads.append(sample[:4] + sample[5:])

        table, cell = take("T")
        require(all(v > 0 and v % 8 == 0 and v + size <= 2**64 for v, size in ((table, 96), (cell, 24)))
                and (cell + 24 <= table or table + 96 <= cell), "bad table or query location")
        for base, size in addresses.values():
            require((base + size <= cell or cell + 24 <= base) and
                    (base + size <= table or table + 96 <= base), "stack intersects live allocation")
        query = take("Q")
        require(query == [cell, addresses[call["key"]][0], len(key), len(key)], f"wrong hash query at call {n}")
        slot = 0
        for j, byte in enumerate(key):
            read(query, j, byte)
            slot = (slot * 3 + byte) % 4

        search = take("S")
        base, extent = addresses[storage[slot]]
        chain = contents[slot]
        require(search == [table + slot * 24, base, len(chain), capacity[slot], cell] and
                extent == capacity[slot] * 48, f"wrong selected bucket at call {n}")
        result = [0, 0]
        for index, ((stored, _), (owner, _)) in enumerate(zip(chain, identities[slot], strict=True)):
            probe = take("P")
            require(probe == search[:4] + [index], f"wrong probe index at call {n}")
            operands = take("C")
            descriptor = operands[:4]
            require(descriptor == [base + 48 * index, addresses[owner][0], len(stored), len(stored)]
                    and operands[4:] == query, f"wrong comparison operands at call {n}")
            probes.append(probe[1:] + descriptor)
            if len(stored) != len(key):
                continue
            for j, byte in enumerate(stored):
                read(descriptor, j, byte)
                read(query, j, key[j])
                if byte != key[j]:
                    break
            else:
                result = [1, index]
                break
        require(take("E") == result, f"wrong selection at call {n}")
        output["tables"].append(table)
        output["queries"].append(query)
        output["searches"].append(search[:4])
        output["probes"].append(probes)
        output["reads"].append(reads)
        output["order"].append(order)
        output["ticks"].append(ticks)
        for op, owner, base, size in events[count:]:
            if op == "A":
                addresses[owner] = base, size
            else:
                del addresses[owner]
        contents, identities = row["buckets"], call["buckets"]
        storage, capacity = call["storage"], row["capacity"]
    require(next(stream, None) is None, "extra search observations")
    require(sum(map(len, output["probes"])) == 56 and sum(map(len, output["reads"])) == 136,
            "wrong plain search coverage")
    return {**raw, **output}


def observe(directory, rows, owners, commands, mode):
    path = directory / "plain.search"
    path.unlink(missing_ok=True)
    raw, _ = arena_capture.observe(directory, rows, owners, commands, len(rows), mode == "Reuse", True)
    if mode == "Fresh":
        base = raw["calls"][0][0][2]
        require(STRIDE <= base and base + arena_capture.EXTENT <= 2**64, "wrong fresh arena base")
        for group in raw["calls"]:
            for op, owner, address, size in group:
                require(address == base + (owner - 1) * STRIDE and size <= STRIDE, "wrong fresh slot")
    return raw, parse(path)


def recording_controls(rows, owners, raw, sites):
    """Replay changed operands from the non-reusing slab. No stale pointer is dereferenced."""
    def at(n, kind):
        return next(i for i, site in enumerate(sites) if site[:2] == [kind, n])

    probe, read = at(11, "P"), at(8, "R")
    stale = sites[at(7, "R")][4]
    require(owners["calls"][6]["key"] == 9 and owners["calls"][7]["key"] == 11 and
            sites[read][4] != stale and sites[at(7, "R")][5:] == sites[read][5:],
            "missing fresh address control")
    edits = [
        ((read, 4), stale, "wrong key read at call 8"),
        ((read, 2), 3, "wrong allocation phase at call 8"),
        ((read, 5), 2**32 + 1, "wrong key read at call 8"),
        ((read, 8), 1, "wrong key read at call 8"),
        ((read, 9), 0, "wrong key read at call 8"),
        ((probe, 0), "R", "wrong search order at call 11"),
        ((probe, 7), 1, "wrong probe index at call 11"),
        ((at(11, "S"), 6), 1, "wrong selected bucket at call 11"),
        ((at(16, "E"), 4), 1, "wrong selection at call 16"),
    ]
    return arena_capture.reject_edits(sites, edits, lambda bad: decode(rows, owners, raw, bad))


def source_controls(directory, code, rows, owners, commands, sanitize):
    # Each alternative is a separate execution of one control binary.
    # All keep the final table, allocations, replies and byte values
    # unchanged. Require rejection by the intended operand check.
    def edit(old, new):
        nonlocal code
        require(code.count(old) == 1, "review plain control site")
        code = code.replace(old, new)

    edit("    v3 = mk_fn25(&(v1));",
         "    v3 = mk_fn25(plain_test == 1 && row == 2 ? &(mk_s5){v1.f0} : &v1);")
    edit("    v5 = mk_fn27(&((*v0).f0.data[v4]), &((*v1)));\n    plain_result(v5);",
         "    v5 = mk_fn27(&v0->f0.data[plain_test == 2 && row == 1 ? 2 : v4], v1);\n    plain_result(v5);")
    edit("        v10 = mk_fn26(&((*v0).ptr[v9].f0), &((*v1)));",
         "        v10 = mk_fn26(&v0->ptr[plain_test == 3 && row == 11 && !v9 ? 1 : v9].f0, v1);")
    edit("        v12 = mk_fn33(&((*v0)), v10);",
         "        v12 = mk_fn33(plain_test == 4 && row == 16 ? v1 : v0, v10);")
    edit("        v13 = mk_fn33(&((*v1)), v10);",
         "        v13 = mk_fn33(plain_test == 5 && row == 18 ? &(mk_s5){v1->f0} : v1, v10);")
    (directory / "process.c").write_text(code, encoding="utf-8")
    harness = directory / "table_cases.c"
    data = harness.read_text()
    loop = "    for (row = 1; row <= count; ++row) {"
    require(data.count(loop) == data.count("#define main store_entry") == 1, "review plain test dispatch")
    harness.write_text(data.replace("#define main store_entry", "static size_t plain_test;\n#define main store_entry")
                       .replace(loop, "    plain_test = number();\n" + loop))
    arena_capture.build(directory, sanitize, True, True)
    errors = ["wrong hash query at call 2", "wrong selected bucket at call 1",
              "wrong comparison operands at call 11", "wrong key read at call 16", "wrong key read at call 18"]
    for case, message in enumerate(errors, 1):
        changed = [str(case) + " " + commands[0], *commands[1:]]
        raw, sites = observe(directory, rows, owners, changed, "Fresh")
        try:
            decode(rows, owners, raw, sites)
        except ValueError as exc:
            if str(exc) != message:
                raise
        else:
            raise ValueError(f"accepted untagged C control {case}")
    return len(errors)


def capture(work: Path, sanitize: bool):
    source = (work / "process.c").read_bytes()
    require(sha256(source).hexdigest() == PROCESS, "review C before recording plain operands")
    rows, owners = arena_capture.inputs(work)
    commands = table_cases_c.inputs(rows).splitlines()[1:]
    code = insert(source.decode("utf-8"))
    output = {}
    with tempfile.TemporaryDirectory(prefix="plain-search-") as tmp:
        directory = Path(tmp)
        (directory / "process.c").write_text(code, encoding="utf-8")
        for f in ("table_cases.c", "payload_observe.c", "plain_observe.c", "arena_observe.c"):
            shutil.copyfile(HERE / f, directory / f)
        for mode in ("System", "Reuse", "Fresh"):
            if mode == "Fresh":
                arena = directory / "arena_observe.c"
                arena.write_text(fresh_slots(arena.read_text()))
            arena_capture.build(directory, sanitize, mode != "System", True)
            raw, sites = observe(directory, rows, owners, commands, mode)
            output[mode] = decode(rows, owners, raw, sites)
        require(output["Reuse"]["reads"][6][0][1:] == output["Reuse"]["reads"][7][0][1:],
                "missing reused address collision")
        edits = recording_controls(rows, owners, raw, sites)
        faults = source_controls(directory, code, rows, owners, commands, sanitize)
    build = "ASan and UBSan" if sanitize else "ordinary C"
    print(f"Matched 35 untagged searches, 56 probes and 136 key reads per layout with {build}. "
          f"Checked system, reused and fresh addresses. Rejected {edits} changed records and "
          f"{faults} changed C operands.", flush=True)
    return output


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--history", required=True, type=Path, metavar="DIR")
    parser.add_argument("--sanitize", action="store_true")
    args = parser.parse_args()
    capture(args.history, args.sanitize)
