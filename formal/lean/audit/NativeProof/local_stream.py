"""Check the raw bytes of the search, allocation and table reply streams."""
import json

import local_wire
from retry_c import require
import table_cases_c

STRIDE = 384
EXTENT = 80 * STRIDE


def _key(address, ptr, size, capacity):
    return address and (ptr or not capacity) and size == capacity <= 8


def _plain(tag, words):
    match tag, words:
        case b"T", [table, cell]:
            return table and cell
        case b"Q", [_, _, _, _]:
            return _key(*words)
        case b"S" | b"P", [address, ptr, size, capacity, operand]:
            return (address and (ptr or not capacity) and size <= capacity <= 8
                    and (operand if tag == b"S" else operand < size))
        case b"C", [_, _, _, _, _, _, _, _]:
            return _key(*words[:4]) and _key(*words[4:])
        case b"R", [address, ptr, size, capacity, requested, actual, byte]:
            return _key(address, ptr, size, capacity) and requested < size and actual < size and byte < 256
        case b"E", [hit, index]:
            return hit <= 1 and (index < 8 if hit else index == 0)
    return False


def search(raw: bytes) -> list:
    """Check the wire types. plain_capture.decode checks operands and execution order."""
    records = []
    for tag, row, tick, fields in local_wire._records(raw, 35):
        words = list(map(local_wire._word, fields))
        require(_plain(tag, words), "malformed plain observation")
        records.append([tag.decode("ascii"), row, tick, *words])
    return records


def compact(record):
    return json.dumps(record, separators=(",", ":"), allow_nan=False).encode("ascii")


def replies(raw: bytes, rows):
    """Accept precisely the stdout emitted for this prefix, including the last LF."""
    if not rows:
        require(not raw, "unexpected table reply for empty run")
        return
    lines = list(local_wire._split(raw))
    requests = table_cases_c.compare(rows, lines)
    for row, line, sizes in zip(rows, lines, requests, strict=True):
        expected = {"attempts": row["attempts"], "requests": sizes, "reply": row["reply"],
                    "previous": row["previous"], "buckets": row["buckets"], "capacity": row["capacity"]}
        require(line == compact(expected), "noncanonical table reply")


def owner_lines(owners, n):
    """Render the independently checked ownership plan in payload_observe.c print order."""
    keys = ("key", "value", "request", "grant", "error", "previous", "inside", "caller", "retired",
            "buckets", "storage")
    records = [{key: call[key] for key in keys} for call in owners["calls"][:n]]
    records.append({key: owners[key][n] for key in ("cleanup", "payload_cleanup")})
    return list(map(compact, records))


def arena(raw: bytes, expected: list[bytes], reuse: bool, fields: bool):
    """Keep the cleanup group even for an execution with no table calls."""
    lines = local_wire._split(raw)
    base = None
    if reuse:
        header = next(lines, b"").split(b" ")
        require(len(header) == 3 and header[0] == b"B" and local_wire._word(header[2]) == EXTENT,
                "bad arena preamble")
        base = local_wire._word(header[1])
        require(base >= STRIDE and base % 8 == 0 and base + EXTENT <= 2**64, "bad arena extent")
    groups, cells = [], []
    for line in lines:
        if line.startswith(b"{"):
            # Match the complete line before any JSON parser can discard duplicate
            # names, accept alternate escapes or normalize whitespace.
            require(len(groups) < len(expected) and line == expected[len(groups)], "changed C owners")
            groups.append([])
            cells.append([])
            continue
        tag, *parts = line.split(b" ")
        if tag == b"D":
            require(fields and 0 < len(groups) < len(expected) and len(parts) == 2
                    and local_wire._image(parts[1], 24), "malformed or misplaced arena field")
            address = local_wire._word(parts[0])
            require(address, "null arena field")
            cells[-1].append([address, parts[1].decode("ascii")])
        else:
            require(tag in (b"A", b"F") and groups and not cells[-1] and len(parts) == 3,
                    "malformed arena observer output")
            owner, address, size = map(local_wire._word, parts)
            require(1 <= owner <= 80 and address and 1 <= size <= STRIDE, "bad arena event")
            groups[-1].append([tag.decode("ascii"), owner, address, size])
    require(groups and len(groups) == len(expected), "incomplete arena observer output")
    return base, groups, cells[:-1]


def mutations(arena_bytes: bytes, search_bytes: bytes, reply_bytes: bytes, rows) -> int:
    """Mutate one original stream at a time without retaining any process addresses."""
    # The caller already matched every owner line against the independent plan.
    # Freeze those bytes as the reference for all variants.
    owners = [line for line in local_wire._split(arena_bytes) if line.startswith(b"{")]
    require(len(owners) == 36, "missing full arena control run")
    reuse = arena_bytes.startswith(b"B ")

    def allocations(raw):
        return arena(raw, owners, reuse, True)

    def answers(raw):
        replies(raw, rows)

    count = 0

    def reject(read, changed):
        nonlocal count
        try:
            read(changed)
        except ValueError:
            count += 1
        else:
            raise ValueError("accepted altered search or arena bytes")

    for read, raw in ((search, search_bytes), (allocations, arena_bytes), (answers, reply_bytes)):
        read(raw)
        for separator in (b"\r", b"\r\n", b"\v", b"\f", b"\x1c", b"\x1d", b"\x1e"):
            changed = raw.replace(b"\n", separator, 1)
            require(changed.decode("ascii").splitlines() == raw.decode("ascii").splitlines(),
                    "changed splitlines control")
            reject(read, changed)
        # Compact JSON has no spaces. Insert the edits after its first colon.
        mark = b":" if read is answers else b" "
        for changed in (raw[:-1], raw+b"\n", b" "+raw, raw[:-1]+b" \n", raw.replace(mark, mark+b" ", 1),
                        raw.replace(mark, b"\t", 1), raw.replace(mark, b"\xff", 1)):
            reject(read, changed)

    def edit(read, raw, tag, index, value):
        lines = raw.split(b"\n")
        i = next(i for i, line in enumerate(lines) if line.startswith(tag+b" "))
        parts = lines[i].split(b" ")
        if value is None:
            parts.pop(index)
        else:
            parts[index] = value
        lines[i] = b" ".join(parts)
        reject(read, b"\n".join(lines))

    overflow = str(2**64).encode("ascii")
    for change in ((b"T", 0, b"X"), (b"T", 1, b"2"), (b"T", 2, b"01"), (b"T", 3, overflow),
                   (b"Q", 6, b"9"), (b"S", 7, b"1 1"), (b"P", 7, b"8"), (b"C", 10, None),
                   (b"R", 9, b"256"), (b"E", 3, b"2")):
        edit(search, search_bytes, *change)

    if reuse:
        edit(allocations, arena_bytes, b"B", 2, b"030720")
    else:
        reject(allocations, b"B 384 30720\n"+arena_bytes)
    for change in ((b"A", 1, b"01"), (b"F", 2, overflow), (b"D", 1, b"+1"),
                   (b"D", 2, b"A"*48), (b"D", 2, b"0"*47)):
        edit(allocations, arena_bytes, *change)
    first, last = owners[0], owners[-1]
    for changed in (first.replace(b'"key":', b'"key":1,"key":', 1), first.replace(b":", b": ", 1),
                    first.replace(b'"key":1,"value":null', b'"value":null,"key":1', 1),
                    first.replace(b'"key":1', b'"key":true', 1), first.replace(b":0", b":-0", 1)):
        reject(allocations, arena_bytes.replace(first, changed, 1))
    reject(allocations, arena_bytes.replace(b'"cleanup"', br'"\u0063leanup"', 1))
    reject(allocations, arena_bytes.replace(last+b"\n", b"", 1))
    field = next(line for line in arena_bytes.split(b"\n") if line.startswith(b"D "))
    reject(allocations, arena_bytes+field+b"\n")
    # These spellings can decode to the same object, including a duplicate field.
    for altered in (b'"attempts":1,"attempts":0', br'"\u0061ttempts":0', b'"attempts":-0',
                    b'"attempts":false', b'"attempts":0.0'):
        reject(answers, reply_bytes.replace(b'"attempts":0', altered, 1))
    reject(answers, reply_bytes.replace(b'"attempts":0,"requests":[]', b'"requests":[],"attempts":0', 1))
    reject(answers, reply_bytes.replace(b'"previous":null', b'"previous":[]', 1))
    reject(answers, reply_bytes.split(b"\n", 1)[1])
    return count
