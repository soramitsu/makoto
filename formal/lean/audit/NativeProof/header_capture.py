"""Replay the inline table headers alongside the untagged search and bucket transfers."""
import argparse
from copy import deepcopy
from pathlib import Path
import shutil
import struct
import tempfile

import arena_capture
import local_capture
import local_wire
import plain_capture
import table_cases_c
import transfer_capture
from retry_c import require

HERE = Path(__file__).resolve().parent
MARK = " /* header observation */"
RESERVE = ("        ((*v0)).ptr = mk_vec_grow(((*v0)).ptr, ((*v0)).len, &((*v0)).cap, "
           "UINT64_C(1), sizeof(mk_s6), _Alignof(mk_s6), &ok);")
CAP = "    *cap = next;"
PLUS = "        ((*v0)).len += 1;"
MINUS = "        ((*v0)).len -= 1;"
WRITES = {
    CAP: "    header_word(0, cap, *cap, 0);",
    RESERVE: "        header_word(1, &v0->ptr, (uintptr_t)v0->ptr, ok);",
    PLUS: "        header_word(2, &v0->len, v0->len, 0);",
    MINUS: "        header_word(3, &v0->len, v0->len, 0);",
}


def insert(source, sites):
    require(MARK not in source, "duplicate header instrumentation")
    lines, seen = [], []
    direct = False
    for line in source.splitlines(keepends=True):
        lines.append(line)
        key = line.removesuffix("\n")
        if key == "static mk_s4 mk_fn21(void) {":
            direct = True
        # The byte append helper contains the same length increment.
        if key in sites and (direct or key != PLUS):
            seen.append(key)
            lines.append(sites[key] + MARK + "\n")
    require(sorted(seen) == sorted(sites), "missing or ambiguous header site")
    require("".join(x for x in lines if not x.endswith(MARK + "\n")) == source,
            "header observations changed source")
    return "".join(lines)


def prepare(directory, source, harness):
    hook = '#include "transfer_observe.c"' + transfer_capture.MARK
    code = insert(source, {hook: '#include "header_observe.c"', **WRITES})
    fixture = insert(harness, {"        inside = 1;": "        header_image('B', &table);",
                               "        inside = 0;": "        header_image('E', &table);"})
    shutil.copyfile(HERE / "header_observe.c", directory / "header_observe.c")
    (directory / "process.c").write_text(code)
    (directory / "table_cases.c").write_text(fixture)
    return code, fixture


def parse(lines):
    # Retain the existing transfer interpretation. Each W's ordinal
    # counts completed transfers, including local saves and empty moves.
    transfers, frames = [], []
    current = None
    searching_done = False
    count = row = clock = 0
    for line in lines:
        tag, *parts = line.split(" ")
        require(len(parts) >= 2 and all(x.isdigit() and len(x) <= 20 for x in parts[:2]),
                "bad header timestamp")
        n, tick = map(int, parts[:2])
        # Check chronology before splitting the shared log. The free
        # hook runs immediately before the allocator advances its clock.
        if n != row:
            require(n == row+1 and current is None and
                    (tag == "B" if n <= 35 else n == 36 and tag == "F"), "bad header row boundary")
            row, clock = n, 0
        require(tick >= clock, "allocation clock went backwards")
        clock = tick + int(tag == "F")
        if tag in ("S", "T", "F"):
            if tag == "S":
                require(current is not None and not searching_done, "misplaced search")
                searching_done = True
            elif tag == "T":
                require(current is not None and searching_done, "transfer outside update")
                count += 1
            else:
                require(current is None or searching_done, "release before search")
            transfers.append(line)
            continue
        boundary = tag in ("B", "E")
        require((boundary and len(parts) == 4) or (tag == "W" and len(parts) == 6),
                "malformed header observation")
        args = parts[:-1] if boundary else parts
        require(all(x.isdigit() and len(x) <= 20 and int(x) < 2**64 and str(int(x)) == x for x in args),
                "malformed header operand")
        n, tick, *data = map(int, args)
        require(n == len(frames)+1, "wrong header row")
        if boundary:
            text = parts[-1]
            require(len(text) == 192 and all(x in "0123456789abcdef" for x in text), "bad table bytes")
            image = [list(v) for v in struct.iter_unpack("<QQQ", bytes.fromhex(text))]
        if tag == "B":
            require(current is None, "second header start")
            current = [data[0], tick, image, []]
            count, searching_done = 0, False
        elif tag == "W":
            require(current is not None and searching_done, "header write outside update")
            site, addr, value, ok = data
            current[3].append([site, tick, count, addr, value, ok])
        else:
            require(current is not None and searching_done and data[0] == current[0], "wrong header end")
            frames.append([*current, tick, image])
            current = None
    require(current is None and len(frames) == 35, "incomplete header trace")
    return transfer_capture.parse_lines(transfers), frames


def expected(row, owner, group, header, slot, base, hit):
    ptr, length, cap = header
    addr = base + slot*24
    tick = int(bool(owner["key"])) + int(bool(owner["value"]))
    if row["op"] == "insert" and hit is None:
        copied = 0
        if owner["grant"]:
            action, serial, ptr, size = group[tick]
            cap = 2*cap if cap else 1
            require((action, serial, size) == ("A", owner["grant"], 48*cap), "wrong header grant")
            copied = int(length != 0)
            tick += 1 + copied
            yield [0, tick, copied, addr+16, cap, 0]
        yield [1, tick, copied, addr, ptr, int(not owner["error"])]
        if not owner["error"]:
            yield [2, tick, copied+1, addr+8, length+1, 0]
    elif row["op"] == "remove" and hit is not None:
        yield [3, tick, 2, addr+8, length-1, 0]


def decode(rows, owners, record, frames):
    table = record["tables"][0]
    image = [[0, 0, 0] for _ in range(4)]
    live = {}
    calls = zip(rows, owners["calls"], record["calls"], record["transfers"], frames, strict=True)
    for n, (row, owner, group, moves, frame) in enumerate(calls, 1):
        base, start, before, writes, end, after = frame
        require(base == table == record["tables"][n-1], f"wrong table address at call {n}")
        # TransferRange separates locals from live grants. The inline
        # table is a separate stack object. Check both ends of each move.
        for _, _, src, dst, width, _, _ in moves:
            require(not width or all(p+width <= base or base+96 <= p for p in (src, dst)),
                    f"transfer intersects table at call {n}")
        require(start == int(bool(owner["key"])) + int(bool(owner["value"])) and
                end == len(group) - len(owner["caller"]), f"wrong header phase at call {n}")
        require(before == image, f"wrong incoming table at call {n}")
        slot = 0
        for b in row["key"]:
            slot = (3*slot+b) % 4
        require(record["searches"][n-1] == [base+24*slot, *image[slot]], "wrong header selection")
        plan = list(expected(row, owner, group, image[slot], slot, base, record["results"][n-1]))
        require(writes == plan, f"wrong header stores at call {n}")
        for _, _, _, addr, value, _ in writes:
            i, offset = divmod(addr-base, 24)
            image[i][offset//8] = value
        for action, serial, p, size in group:
            if action == "A":
                require(p+size <= base or base+96 <= p, "header intersects a grant")
                live[serial] = p
            else:
                del live[serial]
        require(after == image, f"wrong outgoing table at call {n}")
        targets = [[live[b] if b else 0, len(chain), cap] for b, chain, cap in
                   zip(owner["storage"], row["buckets"], row["capacity"], strict=True)]
        require(image == targets, "header replay disagrees with logical history")
    counts = [sum(w[0] == k for f in frames for w in f[3]) for k in range(4)]
    require(counts == [7, 15, 10, 10], "wrong header coverage")
    return {**record, "headers": frames}


def separation_controls(rows, owners, record, sites, frames, overlaps):
    # These locals remain disjoint from all grants. Redirect them into
    # the table, including a one-word overlap at either boundary.
    base = record["tables"][0]
    for n, op, port, offset in ((5, transfer_capture.APPEND, 4, 0),
                                (5, transfer_capture.APPEND, 4, -40),
                                (16, transfer_capture.SAVE, 6, 72),
                                (16, transfer_capture.SAVE, 6, 88)):
        changed = deepcopy(sites)
        item, = [x for x in changed if x[:2] == ["T", n] and x[3] == op]
        item[port] = base+offset
        redirected = transfer_capture.decode(rows, owners, record, changed)
        try:
            decode(rows, owners, redirected, frames)
        except ValueError as exc:
            if str(exc) != f"transfer intersects table at call {n}":
                raise
            if overlaps is not None:
                overlaps.append((base, record["transfers"][n-1], redirected["transfers"][n-1]))
        else:
            raise ValueError("accepted a transfer into the inline table")


def markers(lines):
    # Retain the tag, row, clock and operation site in original file
    # order. These four columns are independent of process addresses.
    result = []
    for line in lines:
        tag, row, tick, *fields = line.split()
        site = int(fields[0]) if tag in ("T", "W", "F") else 0
        result.append([ord(tag), int(row), int(tick), site])
    require(len(result) == 242, "incomplete table log")
    return result


def ordering_controls(lines):
    rejected = []

    def move(marker, dest, message):
        changed = lines.copy()
        src, = [i for i, x in enumerate(changed) if x.startswith(marker)]
        item = changed.pop(src)
        at, = [i for i, x in enumerate(changed) if x.startswith(dest)]
        changed.insert(at+1, item)
        try:
            parse(changed)
        except ValueError as exc:
            if str(exc) != message:
                raise
            rejected.append(markers(changed))
        else:
            raise ValueError("accepted reordering of combined header log")

    # Splitting into two individually valid logs would hide these edits.
    move("F 10 ", "W 10 3 0 ", "allocation clock went backwards")
    move("T 16 1 2 ", "E 16 ", "allocation clock went backwards")
    move("T 4 1 2 ", "E 4 ", "transfer outside update")
    move("S 22 ", "T 22 1 3 ", "transfer outside update")
    move("F 9 1 ", "E 9 ", "allocation clock went backwards")
    return rejected


def observe(directory, rows, owners, commands, mode, combined=False):
    path = directory / "transfer.log"
    path.unlink(missing_ok=True)
    raw, reads = plain_capture.observe(directory, rows, owners, commands, mode)
    lines = local_wire.lines(path.read_bytes())
    if combined:
        lines, local_rows = local_capture.split(lines)
    sites, frames = parse(lines)
    record = plain_capture.decode(rows, owners, raw, reads)
    if combined:
        record["locals"] = local_rows
    return transfer_capture.decode(rows, owners, record, sites), sites, frames, lines


def edits(rows, owners, record, frames, negatives):
    def reject(n, path, replacement, field="stores"):
        changed = deepcopy(frames)
        target = changed[n-1]
        for k in path[:-1]:
            target = target[k]
        require(target[path[-1]] != replacement, "ineffective header control")
        target[path[-1]] = replacement
        expected_message = (f"wrong header stores at call {n}" if field == "stores"
                            else f"wrong {field} table at call {n}")
        try:
            decode(rows, owners, record, changed)
        except ValueError as exc:
            if str(exc) != expected_message:
                raise
            if negatives is not None:
                negatives.append((record, n, frames[n-1], changed[n-1]))
        else:
            raise ValueError("accepted changed header")

    growth = frames[9][3]
    reject(2, [3], [])                              # even refusal assigns the pointer
    reject(9, [3, 0, 5], 1)                         # status only
    reject(10, [3, 0, 1], 1)                        # before old release
    reject(10, [3, 0, 2], 0)                        # before copy
    reject(10, [3, 0, 3], growth[0][3] + 24)         # another bucket
    reject(10, [3, 1, 4], frames[9][2][1][0])        # retired pointer bits
    reject(10, [3], [growth[1], growth[0], growth[2]])
    reject(13, [3], frames[12][3][1:])              # no-op pointer assignment
    reject(13, [3, 1, 2], 0)                        # length before append
    reject(16, [3], frames[12][3][:1])              # spurious store on a hit
    reject(22, [3, 0, 2], 1)                        # length before shift
    reject(23, [3, 0, 2], 1)                        # even a zero-width shift precedes it
    reject(24, [2, 0, 1], 2, "incoming")
    reject(35, [5, 1, 2], 0, "outgoing")             # retained empty bucket


def variants(directory, code, fixture, rows, owners, commands, sanitize, negatives):
    # Vary the actual assignment, then restore the intended state before
    # the next program use. Even checking all 96 final bytes cannot tell.
    def change(old, new, restore):
        nonlocal code
        block = old+"\n"+WRITES[old]+MARK
        require(code.count(block) == 1, "review header control site")
        code = code.replace(block, new+"\n"+WRITES[old]+MARK+"\n"+restore)

    change(CAP, "    *cap = next + (mutant == 1 && row == 10);", CAP)
    lhs, rhs = RESERVE.split(" = ")
    change(RESERVE, "        mk_s6 *result = "+rhs+"\n"+lhs+" = "
           "((mutant == 2 && row == 9) || (mutant == 3 && row == 13)) ? NULL : result;",
           lhs+" = result;")
    change(PLUS, PLUS.replace("+= 1", "+= !(mutant == 4 && row == 10)"),
           "        if (mutant == 4 && row == 10) v0->len += 1;")
    change(MINUS, MINUS.replace("-= 1", "-= !(mutant == 5 && row == 23)"),
           "        if (mutant == 5 && row == 23) v0->len -= 1;")
    loop = "    for (row = 1; row <= count; ++row) {"
    require(fixture.count(loop) == fixture.count("#define main store_entry") == 1, "review header harness")
    (directory / "process.c").write_text(code)
    (directory / "table_cases.c").write_text(fixture.replace("#define main store_entry",
        "static size_t mutant;\n#define main store_entry").replace(loop, "    mutant = number();\n"+loop))
    arena_capture.build(directory, sanitize, True, True)
    for case, n in enumerate((10, 9, 13, 10, 23), 1):
        data = [f"{case} " + commands[0], *commands[1:]]
        raw, _, frames, _ = observe(directory, rows, owners, data, "Fresh")
        try:
            decode(rows, owners, raw, frames)
        except ValueError as exc:
            if str(exc) != f"wrong header stores at call {n}":
                raise
        else:
            raise ValueError(f"accepted changed header operation {case}")
        # Repair only the changed word, in this process's address space.
        bad = frames[n-1]
        fixed = deepcopy(bad)
        index = (0, 0, 0, 2, 0)[case-1]
        field = (2, 0, 0, 1, 1)[case-1]
        fixed[3][index][4] = fixed[5][1][field]
        frames[n-1] = fixed
        decode(rows, owners, raw, frames)
        if negatives is not None:
            negatives.append((raw, n, fixed, bad))


def capture(work, sanitize, rejected=None, negatives=None, overlaps=None, locals_rejected=None, *,
            readback=False):
    rows, owners = arena_capture.inputs(work)
    commands = table_cases_c.inputs(rows).splitlines()[1:]
    # The branch observer in turn uses the header decoder above.
    import local_guard_capture
    with tempfile.TemporaryDirectory(prefix="table-header-") as tmp:
        directory = Path(tmp)
        source = transfer_capture.prepare(directory, work)
        harness = (directory / "table_cases.c").read_text()
        code, fixture = prepare(directory, source, harness)
        local_code, local_fixture = local_capture.prepare(directory, code, fixture)
        records, sites, _ = local_guard_capture.run(
            directory, rows, owners, commands, local_code, local_fixture, sanitize, readback=readback)
        record = records["Fresh"]
        frames = record["headers"]
        separation_controls(rows, owners, records["Fresh"], sites, frames, overlaps)
        changes = transfer_capture.changed_records(rows, owners, record, sites, rejected)
        edits(rows, owners, record, frames, negatives)

        def altered(data):
            raw, _, images, _ = observe(directory, rows, owners, data, "Fresh", combined=True)
            return decode(rows, owners, raw, images)

        variants_in_log = local_capture.edits(rows, owners, record, locals_rejected)
        variants_in_c = local_capture.variants(directory, local_code, local_fixture, rows, owners, commands,
                                              sanitize, altered, locals_rejected)
        variants(directory, code, fixture, rows, owners, commands, sanitize, negatives)
        # Use the original transfer harness for its separate C controls.
        (directory / "table_cases.c").write_text(harness)
        controls = transfer_capture.changed_operands(directory, source, rows, owners, commands, sanitize, rejected)
    mode = "ASan and UBSan" if sanitize else "ordinary C"
    print(f"Checked 548 local observations at 41 sites and 693 descriptors per layout with {mode}. "
          f"Rejected {variants_in_log} changed local records and {variants_in_c} changed C paths.", flush=True)
    print(f"Checked 45 transfers (1,872 bytes), 50 frees and 306 reconstructed descriptors "
          f"per layout in three layouts with {mode}. Rejected {changes} altered records and "
          f"{controls} changed C operations.", flush=True)
    print(f"Checked 42 header writes and 70 full table images per layout with {mode}. "
          "Rejected 5 reordered logs, 4 table overlaps, 14 changed header records and 5 transient C stores.",
          flush=True)
    return records


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--history", type=Path, required=True)
    parser.add_argument("--sanitize", action="store_true")
    parser.add_argument("--readback", action="store_true", help="check each stdio submission")
    args = parser.parse_args()
    capture(args.history, args.sanitize, readback=args.readback)
