"""Check the live operands and object bytes of direct table writes, moves and releases."""
import argparse
from hashlib import sha256
from pathlib import Path
import re
import shutil
import tempfile

import arena_capture
import local_wire
import plain_capture
import table_cases_c
from retry_c import require
from wide_reserve import PROCESS

HERE = Path(__file__).resolve().parent
MARK = " /* transfer observation */"
COPY, APPEND, REPLACE, REMOVE, SHIFT, SAVE = range(6)


def insert(source):
    """Keep the original assignments and intercept the two library calls at their sites."""
    require(MARK not in source, "duplicate transfer instrumentation")
    sites = {
        "static inline void *mk_heap_alloc(uint64_t size, uint64_t align) {":
            ('#include "transfer_observe.c"', None),
        "        free(p);": ("        transfer_free(0, p, old_size, align);", None),
        "    free(p);": ("    transfer_free(1, p, size, align);", None),
        "        memcpy(q, p, (size_t)(old_size < new_size ? old_size : new_size));":
            ("#define memcpy(d,s,n) transfer_copy(0, (d), (s), (n))", None),
        "        memmove(&((*v0)).ptr[at], &((*v0)).ptr[at + 1], "
        "(size_t)(((*v0)).len - at - 1) * sizeof(mk_s6));":
            ("#define memmove(d,s,n) transfer_copy(4, (d), (s), (n))", None),
        "        ((*v0)).ptr[((*v0)).len] = v1;":
            ("        transfer_begin(1, &v1, sizeof(v1));", "        transfer_end(&v0->ptr[v0->len]);"),
        "        mk_vec_uint8_t previous = (*v0).f1;":
            ("        transfer_begin(5, &v0->f1, sizeof(v0->f1));", "        transfer_end(&previous);"),
        "        (*v0).f1 = v1;":
            ("        transfer_begin(2, &v1, sizeof(v1));", "        transfer_end(&v0->f1);"),
        "        mk_s6 removed = ((*v0)).ptr[at];":
            ("        transfer_begin(3, &v0->ptr[at], sizeof(mk_s6));", "        transfer_end(&removed);"),
    }
    for v in ("v5", "v6"):
        sites[f"    plain_result({v});" + plain_capture.MARK] = (None, "    transfer_search();")
    lines, seen = [], []
    # The linked-list and table helpers share two assignment spellings.
    direct = False
    for line in source.splitlines(keepends=True):
        key = line.removesuffix("\n")
        if key == "static mk_s4 mk_fn21(void) {":
            direct = True
        if not direct and key in ("        ((*v0)).ptr[((*v0)).len] = v1;", "        (*v0).f1 = v1;"):
            lines.append(line)
            continue
        if key in sites:
            seen.append(key)
        before, after = sites.get(key, (None, None))
        if before and before.startswith("#define "):
            name = before.split()[1].split("(")[0]
            lines.append(f'#pragma push_macro("{name}")' + MARK + "\n")
            lines.append(f"#undef {name}" + MARK + "\n")
            after = f'#pragma pop_macro("{name}")'
        if before:
            lines.append(before + MARK + "\n")
        lines.append(line)
        if after:
            lines.append(after + MARK + "\n")
    require(sorted(seen) == sorted(sites), "missing or ambiguous transfer site")
    require("".join(s for s in lines if not s.endswith(MARK + "\n")) == source, "transfer probe changed C")
    return "".join(lines)


def words(data, n):
    require(n <= 384 and n % 24 == 0 and (data == "-" if n == 0 else
            len(data) == 2*n and re.fullmatch("[0-9a-f]+", data)), "malformed transfer bytes")
    return [int.from_bytes(bytes.fromhex(data[i:i+48]), "little") for i in range(0, 2*n, 48)]


def parse(path):
    return parse_lines(local_wire.lines(path.read_bytes()))


def parse_lines(lines):
    result = []
    for line in lines:
        tag, *parts = line.split(" ")
        require(tag in ("S", "F", "T") and len(parts) == {"S": 2, "F": 6, "T": 8}[tag],
                "malformed transfer record")
        if tag == "T":
            hex1, hex2 = parts[5], parts[7]
            parts = parts[:5] + parts[6:7]
        require(all(x.isdigit() and len(x) <= 20 and int(x) < 2**64 and str(int(x)) == x for x in parts),
                "malformed transfer operand")
        values = list(map(int, parts))
        if tag == "T":
            values += [words(hex1, values[4]), words(hex2, values[4])]
        result.append([tag, *values])
    return result


def operations(row, owner, hit, slot, previous):
    chain = previous["buckets"][slot]
    old = previous["storage"][slot]
    tick = int(bool(owner["key"])) + int(bool(owner["value"]))
    if hit is not None:
        key, value = chain[hit]
        at = 48 * hit
        if row["op"] == "insert":
            yield SAVE, tick, old, at + 24, 0, 0, [value]
            yield REPLACE, tick, 0, 0, old, at + 24, [owner["value"]]
        else:
            yield REMOVE, tick, old, at, 0, 0, [key, value]
            yield SHIFT, tick, old, at + 48, old, at, [p for e in chain[hit+1:] for p in e]
    elif row["op"] == "insert" and not owner["error"]:
        new = owner["storage"][slot]
        if owner["grant"]:
            tick += 1
            if old:
                yield COPY, tick, old, 0, new, 0, [p for e in chain for p in e]
                tick += 1
        yield APPEND, tick, 0, 0, new, 48 * len(chain), [owner["key"], owner["value"]]


def observe(directory, rows, owners, commands, mode):
    path = directory / "transfer.log"
    path.unlink(missing_ok=True)
    raw, sites = plain_capture.observe(directory, rows, owners, commands, mode)
    return plain_capture.decode(rows, owners, raw, sites), parse(path)


def prepare(directory, work):
    source = (work / "process.c").read_bytes()
    require(sha256(source).hexdigest() == PROCESS, "review C before recording transfers")
    code = insert(plain_capture.insert(source.decode("utf-8")))
    (directory / "process.c").write_text(code)
    for file in ("table_cases.c", "payload_observe.c", "plain_observe.c", "arena_observe.c", "transfer_observe.c"):
        shutil.copyfile(HERE / file, directory / file)
    return code


def decode(rows, owners, record, observations):
    """Replay bucket bytes from allocation to release without loading a later snapshot."""
    stream = iter(observations)
    live, buckets = {}, {}
    moves, frees = [], []
    prior = {"buckets": [[], [], [], []], "storage": [0]*4}

    def take(tag):
        data = next(stream, None)
        require(data and data[:2] == [tag, i], f"wrong transfer order at call {i}")
        return data[2:]

    def field(p):
        if not p:
            return 0
        require(p in live and p not in buckets, f"missing live payload at call {i}")
        ptr, length = live[p]
        return ptr + (length << 64) + (length << 128)

    def port(owner, off, addr, n):
        if owner:
            require(owner in buckets and addr == live[owner][0] + off and off+n <= live[owner][1],
                    f"wrong bucket operand at call {i}")
        else:
            require(n and 0 < addr and addr % 8 == 0 and addr+n <= 2**64 and
                    all(addr+n <= base or base+size <= addr for base, size in live.values()),
                    f"wrong local operand at call {i}")

    def step(op):
        kind, tick, src, start, dst, end, ids = op
        clock, tag, p, n, q, before, after = take("T")
        require((clock, tag) == (tick, kind), f"wrong transfer phase at call {i}")
        require(n == 24*len(ids), f"wrong transfer width at call {i}")
        port(src, start, p, n)
        port(dst, end, q, n)
        require((p == q+48 if kind == SHIFT else p+n <= q or q+n <= p),
                f"wrong transfer overlap at call {i}")
        require(before == [field(owner) for owner in ids], f"wrong transfer input at call {i}")
        require(after == before, f"wrong transfer output at call {i}")
        if src:
            require(before == buckets[src][start//24:(start+n)//24], f"changed source cell at call {i}")
        if dst:
            buckets[dst][end//24:(end+n)//24] = before
        moves[-1].append([tag, clock, p, q, n, before, after])

    for i, events in enumerate(record["calls"] + record["cleanup"], 1):
        frees.append([])
        if i <= len(rows):
            moves.append([])
            row, call = rows[i-1], owners["calls"][i-1]
            start = int(bool(call["key"])) + int(bool(call["value"]))
            require(take("S") == [start], f"wrong search phase at call {i}")
            slot = 0
            for b in row["key"]:
                slot = (3*slot+b) % 4
            ops = list(operations(row, call, record["results"][i-1], slot, prior))
            retired = call["retired"]
        else:
            ops, retired = [], []
        for tick in range(len(events)+1):
            while ops and ops[0][1] == tick:
                step(ops.pop(0))
            if tick == len(events):
                break
            action, owner, addr, n = events[tick]
            if action == "A":
                live[owner] = addr, n
                if n > 8:
                    require(n % 48 == 0, "bad table allocation size")
                    buckets[owner] = [0] * (n//24)
            else:
                raw = take("F")
                expected = [tick, int(owner not in retired), addr, n, 8 if owner in buckets else 1]
                require(raw == expected and live.get(owner) == (addr, n), f"wrong release at call {i}")
                frees[-1].append(raw)
                del live[owner]
                buckets.pop(owner, None)
        require(not ops, f"missing transfer at call {i}")
        if i <= len(rows):
            fields = []
            for owner, entries in zip(call["storage"], call["buckets"], strict=True):
                if owner:
                    fields.extend([live[owner][0] + k*24, word.to_bytes(24, "little").hex()]
                                  for k, word in enumerate(buckets[owner][:2*len(entries)]))
            require(fields == record["fields"][i-1], f"wrong reconstructed bucket bytes at call {i}")
            prior = call
    require(not live and not buckets and next(stream, None) is None, "incomplete transfer cleanup")
    all_ops = [op for group in moves for op in group]
    require([sum(op[0] == k for op in all_ops) for k in range(6)] == [3, 10, 6, 10, 10, 6] and
            sum(op[4] for op in all_ops) == 1872 and sum(map(len, frees)) == 50, "wrong transfer coverage")
    return {**record, "transfers": moves, "releases": frees}


def changed_records(rows, owners, record, sites, rejections):
    def at(tag, row, kind):
        return next(i for i, site in enumerate(sites) if site[:2] == [tag, row] and site[3] == kind)

    copy, shift, empty = at("T", 10, COPY), at("T", 22, SHIFT), at("T", 23, SHIFT)
    append, save = at("T", 5, APPEND), at("T", 16, SAVE)
    old, key, last = at("F", 10, 0), at("F", 7, 1), at("F", 36, 1)
    changes = [
        ((copy, 2), 3, "wrong transfer phase at call 10"),
        ((copy, 6), sites[copy][4], "wrong bucket operand at call 10"),
        ((shift, 3), COPY, "wrong transfer phase at call 22"),
        ((shift, 7, 0), sites[shift][7][2], "wrong transfer input at call 22"),
        ((shift, 8, 1), 2**128, "wrong transfer output at call 22"),
        ((empty, 4), sites[empty][6], "wrong bucket operand at call 23"),
        ((empty, 5), 48, "wrong transfer width at call 23"),
        ((append, 4), sites[append][6], "wrong local operand at call 5"),
        ((save, 4), sites[save][4]-24, "wrong bucket operand at call 16"),
        ((old, 3), 1, "wrong release at call 10"),
        ((key, 4), sites[key+1][4], "wrong release at call 7"),
        ((last, 6), 1, "wrong release at call 36"),
        ((last, 5), 96, "wrong release at call 36"),
    ]

    def check(bad):
        if rejections is not None:
            rejections.append((record, sites, bad))
        decode(rows, owners, record, bad)

    return arena_capture.reject_edits(sites, changes, check)


def changed_operands(directory, code, rows, owners, commands, sanitize, rejections):
    # Exercise the original library calls with valid, result-equivalent
    # substitutions. Never read the one-past endpoint of a full bucket.
    def edit(old, new):
        nonlocal code
        require(code.count(old) == 1, "ambiguous changed C site")
        code = code.replace(old, new)

    edit("        memcpy(q, p, (size_t)(old_size",
         """        _Alignas(mk_s6) unsigned char twin[48 * MAX_CHAIN];
        if (variant == 1 && row == 10) (memcpy)(twin, p, old_size);
        memcpy(q, variant == 1 && row == 10 ? twin : p, (size_t)(old_size""")
    edit("        memmove(&((*v0)).ptr[at], &((*v0)).ptr[at + 1], (size_t)(((*v0)).len - at - 1) * sizeof(mk_s6));",
         """        mk_s6 shadow[MAX_CHAIN];
        size_t n = v0->len - at - 1;
        if (variant == 2 && row == 22) (memcpy)(shadow, v0->ptr + at + 1, n * sizeof(mk_s6));
        memmove(v0->ptr + at + (variant == 4 && row == 23),
                variant == 2 && row == 22 ? shadow : v0->ptr + at + !(variant == 3 && row == 23),
                (n + (variant == 5 && row == 23)) * sizeof(mk_s6));""")
    # Call 23 removes the last entry with spare capacity. The extra
    # 48 bytes in variant 5 are inside that allocation and become dead.
    require(len(rows[21]["buckets"][1]) == 4 and rows[21]["capacity"][1] == 8,
            "missing tail control capacity")
    (directory / "process.c").write_text(code)
    harness = directory / "table_cases.c"
    text = harness.read_text()
    loop = "    for (row = 1; row <= count; ++row) {"
    require(text.count(loop) == text.count("#define main store_entry") == 1, "review transfer test harness")
    harness.write_text(text.replace("#define main store_entry", "static size_t variant;\n#define main store_entry")
                       .replace(loop, "    variant = number();\n" + loop))
    arena_capture.build(directory, sanitize, True, True)
    for case, n in enumerate([10, 22, 23, 23, 23], 1):
        data = [f"{case} " + commands[0], *commands[1:]]
        raw, sites = observe(directory, rows, owners, data, "Fresh")
        expected = f"wrong transfer width at call {n}" if case == 5 else f"wrong bucket operand at call {n}"
        try:
            decode(rows, owners, raw, sites)
        except ValueError as exc:
            if str(exc) != expected:
                raise
            if rejections is not None:
                # Process addresses change. Repair the row from this run's grants.
                rejections.append((raw, None, sites))
        else:
            raise ValueError(f"accepted changed transfer {case}")
    return 5


def capture(work, sanitize, rejections=None):
    rows, owners = arena_capture.inputs(work)
    commands = table_cases_c.inputs(rows).splitlines()[1:]
    records = {}
    with tempfile.TemporaryDirectory(prefix="table-transfer-") as tmp:
        directory = Path(tmp)
        code = prepare(directory, work)
        for mode in ("System", "Reuse", "Fresh"):
            if mode == "Fresh":
                arena = directory / "arena_observe.c"
                arena.write_text(plain_capture.fresh_slots(arena.read_text()))
            arena_capture.build(directory, sanitize, mode != "System", True)
            raw, sites = observe(directory, rows, owners, commands, mode)
            records[mode] = decode(rows, owners, raw, sites)
        changes = changed_records(rows, owners, raw, sites, rejections)
        controls = changed_operands(directory, code, rows, owners, commands, sanitize, rejections)
    mode = "ASan and UBSan" if sanitize else "ordinary C"
    print(f"Checked 45 transfers (1,872 bytes), 50 frees and 306 reconstructed descriptors "
          f"per layout in three layouts with {mode}. Rejected {changes} altered records and "
          f"{controls} changed C operations.", flush=True)
    return records


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--history", type=Path, required=True)
    parser.add_argument("--sanitize", action="store_true")
    args = parser.parse_args()
    capture(args.history, args.sanitize)
