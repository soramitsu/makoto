"""Edit second-row captures in memory with both slots reused at unchanged extents."""
import local_stream
from retry_c import require


def field(line, column, value):
    words = line.split(b" ")
    words[column] = value
    return b" ".join(words)


def registry_edits(err):
    # Both old pointers are reused for new owners. A stale A or F differs
    # only in its ID. The second row has different one-byte contents.
    first, second = [i for i, line in enumerate(err) if line.startswith(b"I ")]
    grants = second + 4
    for i in range(4):
        new = err[grants+i].split()
        stale = err[first+4+i].split()
        require(new[0] == stale[0] and new[2:] == stale[2:] and new[1] != stale[1],
                "control needs identical slot and size with different owner")
        yield "stale event", grants+i, 1, [err[first+4+i]], "wrong arena event or serial"
        reason = "wrong arena grant" if i < 2 else "wrong live range on release"
        yield "wrong extent", grants+i, 1, [field(err[grants+i], 3, b"2")], reason
    yield "stale owner row", second+3, 1, [err[first+3]], "changed C owners"
    yield "stale event prefix", grants, 0, err[first+4:first+8], "wrong arena event count"
    yield "unreleased payload", grants+3, 1, [], "wrong arena event count"
    ptr, other = [err[i].split()[2] for i in (grants, grants+1)]
    yield "skipped slot", grants, 1, [field(err[grants], 2, other)], "wrong arena slot"
    yield "overlap", grants+1, 1, [field(err[grants+1], 2, ptr)], "overlapping live allocations"
    yield "wrong release", grants+2, 1, [field(err[grants+2], 2, other)], "wrong live range on release"

    mismatch = "wrong registration image"
    yield "stale registry", second+1, 2, err[first+1:first+3], mismatch
    yield "swapped slots", second+1, 2, err[second+1:second+3][::-1], mismatch
    yield "extra slot", second+3, 0, [err[second+1]], "extra registration"
    for i in range(second, second+3):
        yield "lost registration", i, 1, [], mismatch
        for j, value in enumerate(err[i].split()[1:], 1):
            # Change the final digit, preserving the widths of both byte images.
            changed = value[:-1] + (b"1" if value[-1:] == b"0" else b"0")
            yield f"registration field {i}/{j}", i, 1, [field(err[i], j, changed)], mismatch
    for j in (1, 2):
        i = second+j
        stale = err[first+j].split()
        original = field(err[i], 10, stale[10])
        yield "stale original", i, 1, [original], mismatch
        yield "stale contents", i, 1, [field(original, 11, stale[11])], mismatch
        yield "stale ID", i, 1, [field(err[i], 6, stale[6])], mismatch


def lookup_edits(lookup):
    other = next(item.split()[4] for item in lookup if item.startswith(b"Q 2 "))
    other = str(int(other) + local_stream.STRIDE).encode("ascii")
    for i, item in enumerate(lookup):
        tag, row, clock, *_ = item.split()
        if row != b"2":
            continue
        require(clock == b"2", "wrong control clock")
        yield "lookup tick", i, 1, [field(item, 2, b"6")], "wrong lookup site or event clock"
        if tag == b"Q":
            yield "lookup pointer", i, 1, [field(item, 4, other)], "wrong query"
        elif tag == b"H":
            yield "lookup stale byte", i, 1, [field(item, 5, b"0")], "wrong hash step"
        elif tag == b"B":
            yield "lookup stale bucket", i, 1, [field(item, 4, other)], "wrong bucket after refusal"
        elif tag == b"E":
            yield "lookup stale growth", i, 1, [field(item, 8, b"0")], "wrong miss or growth"


def reject(validate, expected, stdout, stderr, queries):
    err, lookup = stderr.splitlines(), queries.splitlines()
    seen = set()
    for lines, edits in ((err, registry_edits(err)), (lookup, lookup_edits(lookup))):
        for name, index, length, replacement, reason in edits:
            changed = lines.copy()
            changed[index:index+length] = replacement
            raw = b"\n".join(changed) + b"\n"
            args = (stderr, raw) if lines is lookup else (raw, queries)
            require(args != (stderr, queries) and args not in seen, f"ineffective reuse control {name}")
            try:
                validate(expected, stdout, *args, True)
            except ValueError as exc:
                if str(exc) != reason:
                    raise ValueError(f"wrong rejection for {name}") from exc
                seen.add(args)
            else:
                raise ValueError(f"accepted altered reuse capture at {name}")
    return len(seen)
