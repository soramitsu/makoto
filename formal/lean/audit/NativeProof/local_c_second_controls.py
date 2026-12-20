"""Corrupt a successful grant, second refusal and caller-owned release in memory."""
from collections import Counter

import local_submission_capture as capture
from retry_c import require


def field(line, index, value):
    words = line.split()
    words[index] = value
    return b" ".join(words)


def splice(lines, i, new):
    return b"\n".join(lines[:i]+new+lines[i+1:])+b"\n"


def changed(data):
    return data[:-1]+(b"0" if data[-1:] != b"0" else b"1")


def events(output, call):
    lines = output.stderr.splitlines()
    first, second, cleanup = [i for i, line in enumerate(lines) if line.startswith(b"{")]
    owners = "changed C owners"
    serial = "wrong arena event or serial"
    yield splice(lines, second, [lines[first]]), owners
    yield splice(lines, second+1, [field(lines[second+1], 1, b"1")]), serial
    yield splice(lines, second+1, []), "wrong arena event count"
    if call.owner["grant"]:
        # The inserted pair holds IDs 3 and 4. Its bucket grant is 5,
        # independently of which concrete addresses the allocator reuses.
        grant = second+3
        ptr = lines[second+1].split()[2]
        yield splice(lines, second, [lines[second].replace(b'"grant":5', b'"grant":3')]), owners
        yield splice(lines, grant, [field(lines[grant], 1, b"3")]), serial
        yield splice(lines, grant, [field(lines[grant], 3, b"24")]), "wrong arena grant"
        yield splice(lines, grant, [field(lines[grant], 2, ptr)]), "overlapping live allocations"
        for i in (grant+1, grant+2):
            yield splice(lines, i, []), "wrong arena field count"
            yield splice(lines, i, [field(lines[i], 1, ptr)]), "wrong arena field position"
            yield splice(lines, i, [changed(lines[i])]), "arena field does not match its live payload"
        yield splice(lines, cleanup, [lines[cleanup].replace(b"3,4,5", b"5,3,4")]), owners
        yield splice(lines, cleanup+3, [field(lines[-1], 3, b"1")]), "wrong live range on release"
        yield splice(lines, cleanup+3, []), "wrong arena event count"
        swapped = lines.copy()
        swapped[-2], swapped[-1] = swapped[-1], swapped[-2]
        yield b"\n".join(swapped)+b"\n", serial
    else:
        if call.owner["error"]:
            wrong = lines[second].replace(b'"inside":[3,4],"caller":[]', b'"inside":[],"caller":[3,4]')
        else:
            wrong = lines[second].replace(b'"inside":[],"caller":[3]', b'"inside":[3],"caller":[]')
        yield splice(lines, second, [wrong]), owners
        yield splice(lines, cleanup-1, [field(lines[cleanup-1], 1, b"1")]), serial
        yield splice(lines, cleanup-1, [field(lines[cleanup-1], 3, b"8")]), "wrong live range on release"


def private(raw, transfer):
    """Change one operand in every record of row two and the final destructor."""
    lines = raw.splitlines()
    for i, line in enumerate(lines):
        tag, row, tick, *fields = line.split()
        if row == b"1":
            continue
        # Single-token S is a transfer marker. A stale-lookup tag, altered
        # decision bit, pointer word or final image nibble must also fail.
        if transfer and tag == b"S":
            yield splice(lines, i, [])
        elif transfer and tag == b"U":
            yield splice(lines, i, [field(line, 3, b"B" if fields[0] == b"E" else b"E")])
        else:
            yield splice(lines, i, [changed(line)])
        if transfer and tag == b"T":
            for pos in (4, 6, 7):
                yield splice(lines, i, [field(line, pos, changed(line.split()[pos]))])
        if transfer and tag == b"F":
            yield splice(lines, i, [field(line, 4, b"0")])
            yield splice(lines, i, [])
        if transfer and tag == b"G" and fields[0] == b"9":
            yield splice(lines, i, [line, line])


def submissions(raw):
    # Keep all file bytes, readbacks and LF completion order unchanged.
    entries = list(capture.entries(raw))

    def encode(seq):
        return b"".join(capture.HEADER.pack(op, fd, tag, len(bs))+bs for op, fd, tag, bs in seq)

    for marker in (b'{"key":3,', b',"request":'):
        at = max(i for i, (op, _, _, data) in enumerate(entries) if op == ord("p") and data.startswith(marker))
        edited = entries.copy()
        _, fd, tag, data = entries[at]
        edited[at] = (ord("s"), fd, tag, data)
        yield encode(edited)
        # The second owner submission belongs before the private stream
        # opens. Moving it across that open preserves every write.
        require(entries[at+4][0] == ord("a"), "review owner interruption")
        yield encode(entries[:at+2]+[entries[at+4]]+entries[at+2:at+4]+entries[at+5:])


def reject(validate, calls, output, reuse):
    seen = set()
    counts = Counter()

    def edit(name, data, reason):
        key = name, data
        require(data != getattr(output, name) and key not in seen, f"ineffective {name} control")
        try:
            validate(calls, output._replace(**{name: data}), reuse, True)
        except ValueError as exc:
            if str(exc) != reason:
                raise ValueError(f"wrong rejection for {name} control {counts[name]+1}") from exc
            seen.add(key)
            counts[name] += 1
        else:
            raise ValueError(f"accepted changed {name} control")

    edit("stdout", output.stdout.splitlines(keepends=True)[0], "wrong reply or bucket contents")
    for data, reason in events(output, calls[-1]):
        edit("stderr", data, reason)
    for name in ("transfer", "search", "lookup"):
        for data in private(getattr(output, name), name == "transfer"):
            edit(name, data, f"wrong {name} stream")
    for data in submissions(output.submissions):
        edit("submissions", data, "wrong primitive or submission order")
    edit("journal", output.journal[:-1], "unaccounted completion order")
    return counts
