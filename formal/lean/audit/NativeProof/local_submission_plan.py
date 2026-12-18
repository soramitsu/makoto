"""Predict each stdio write from the independently validated destination files.

Within a file the print recipes fix the primitive and exact nonempty payload.
The separate byte destination check fixes how these five sequences interleave.
"""
import json

from local_stream import compact
from retry_c import require

PRINTF, PUTS, PUTC = b"pst"


def items(values):
    # The comma is part of the same printf as the number (or owner pair).
    for i, value in enumerate(values):
        yield PRINTF, (b"," if i else b"") + compact(value)


def array(values):
    yield PUTC, b"["
    yield from items(values)
    yield PUTC, b"]"


def arena(line):
    # arena_observe.c prints a whole slab header, event or descriptor at once.
    if not line.startswith(b"{"):
        require(line[:1] in (b"B", b"A", b"F", b"D"), "unknown arena record")
        yield PRINTF, line + b"\n"
        return
    # payload_observe.c uses fputs for null owners, including the borrowed key case.
    row = json.loads(line)
    if "cleanup" in row:
        yield PUTS, b'{"cleanup":'
        yield from array(row["cleanup"])
        yield PUTS, b',"payload_cleanup":'
        yield from array(row["payload_cleanup"])
        yield PUTS, b"}\n"
        return
    yield PRINTF, b'{"key":%d,"value":' % row["key"]
    yield PUTS if row["value"] is None else PRINTF, compact(row["value"])
    yield PRINTF, b',"request":%d,"grant":%d,"error":%s,"previous":' % (
        row["request"], row["grant"], compact(row["error"]))
    yield PUTS if row["previous"] is None else PRINTF, compact(row["previous"])
    for key in ("inside", "caller", "retired"):
        yield PUTS, b"," + compact(key) + b":"
        yield from array(row[key])
    yield PUTS, b',"buckets":['
    for i, bucket in enumerate(row["buckets"]):
        if i:
            yield PUTC, b","
        yield from array(bucket)
    yield PUTS, b'],"storage":['
    yield from items(row["storage"])
    yield PUTS, b"]}\n"


def reply(line):
    # table_cases.c emits a null previous value by printf. In a snapshot
    # every pair and every vector has its own putchar delimiters.
    row = json.loads(line)
    yield PRINTF, b'{"attempts":%d,"requests":[' % row["attempts"]
    yield from items(row["requests"])
    yield PRINTF, b'],"reply":%s,"previous":' % compact(row["reply"])
    if row["previous"] is None:
        yield PRINTF, b"null"
    else:
        yield from array(row["previous"])
    yield PRINTF, b',"buckets":['
    for i, bucket in enumerate(row["buckets"]):
        if i:
            yield PUTC, b","
        yield PUTC, b"["
        for j, (key, value) in enumerate(bucket):
            if j:
                yield PUTC, b","
            yield PUTC, b"["
            yield from array(key)
            yield PUTC, b","
            yield from array(value)
            yield PUTC, b"]"
        yield PUTC, b"]"
    yield PRINTF, b'],"capacity":['
    yield from items(row["capacity"])
    yield PRINTF, b"]}\n"


def transfer(line):
    # Each transfer_hex is one fputs, including "-" on a zero-byte move.
    kind = line.split(b" ", 1)[0]
    if kind == b"T":
        head, source, address, target = line.rsplit(b" ", 3)
        yield PRINTF, head + b" "
        yield PUTS, source
        yield PRINTF, b" " + address + b" "
        yield PUTS, target
    elif kind in (b"B", b"E", b"L"):
        head, image = line.rsplit(b" ", 1)
        yield PRINTF, head + b" "
        yield PUTS, image
    else:
        require(kind in (b"U", b"G", b"D", b"F", b"W", b"S"), "unknown transfer record")
        yield PRINTF, line
    yield PUTC, b"\n"


def search(line, lookup):
    # Both plain_site and lookup_site first print the tag, row and tick.
    # Each plain_key or lookup_vector then prints exactly four fields.
    kind, row, tick, *args = line.split(b" ")
    yield PRINTF, b" ".join((kind, row, tick))
    if lookup and kind == b"K":
        yield PRINTF, b" " + args[0]
        yield PRINTF, b" " + b" ".join(args[1:5])
        for byte in args[5:]:
            yield PRINTF, b" " + byte
        yield PUTC, b"\n"
        return
    if kind == b"Q" or (not lookup and kind in (b"C", b"R")):
        yield PRINTF, b" " + b" ".join(args[:4])
        args = args[4:]
        if kind == b"C":
            yield PRINTF, b" " + b" ".join(args)
        if kind != b"R":
            yield PUTC, b"\n"
            return
    elif lookup and kind == b"H":
        # lookup_read precedes the separate lookup_hash of the new slot.
        yield PRINTF, b" " + b" ".join(args[:3])
        args = args[3:]
    else:
        valid = (b"B", b"P", b"C", b"E") if lookup else (b"T", b"S", b"P", b"E")
        require(kind in valid, "unknown search record")
    yield PRINTF, b" " + b" ".join(args) + b"\n"


def plan(files):
    recipes = (arena, lambda line: search(line, False), reply, transfer, lambda line: search(line, True))
    result = {}
    for tag, data, recipe in zip(b"APRTL", files, recipes, strict=True):
        writes = [write for line in data.splitlines() for write in recipe(line)]
        require(all(bs for _, bs in writes) and b"".join(bs for _, bs in writes) == data,
                "incomplete stdio recipe")
        result[tag] = writes
    return result


def check(raw, files):
    import local_submission_capture as capture

    expected = plan(files)
    actual = {d: [] for d in expected}
    for op, _, d, data in capture.entries(raw):
        if op in b"waco":
            continue
        require(op in capture.WRITES and d in actual, "unknown stdio write")
        actual[d].append((op, data))
    require(actual == expected, "wrong stdio primitive or call boundary")


def controls(raw, files):
    """Change paired records without changing file bytes, LF order or API counts."""
    import local_submission_capture as capture

    check(raw, files)
    events = list(capture.entries(raw))

    def reject(changed):
        altered = b"".join(capture.HEADER.pack(op, fd, d, len(bs)) + bs for op, fd, d, bs in changed)
        try:
            check(altered, files)
        except ValueError as exc:
            if str(exc) != "wrong stdio primitive or call boundary":
                raise
        else:
            raise ValueError("accepted altered stdio recipe")

    # Swap the primitive labels on a formatted write and a string write.
    swapped = events.copy()
    for before, after in ((PRINTF, PUTS), (PUTS, PRINTF)):
        i = next(i for i, event in enumerate(events) if event[0] == before)
        swapped[i] = (after, *events[i][1:])
    reject(swapped)
    # Move one byte across two adjacent printf boundaries in both projections.
    for i, (op, fd, d, left) in enumerate(events[:-3]):
        if op != PRINTF or len(left) < 2 or left.endswith(b"\n") or events[i+2][:3] != (PRINTF, fd, d):
            continue
        right = events[i+2][3]
        changed = events.copy()
        for j, bs in enumerate((left[:-1], left[-1:] + right)):
            at = i + 2*j
            changed[at:at+2] = [(PRINTF, fd, d, bs), (ord("o"), fd, d, bs)]
        reject(changed)
        return 2
    raise ValueError("missing adjacent formatted writes")
