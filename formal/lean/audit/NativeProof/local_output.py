"""Compare the order of completed stdio lines with all five captured byte streams."""
from pathlib import Path
import shutil

from retry_c import require

HERE = Path(__file__).resolve().parent
INCLUDE = '#include "local_output_observe.c"\n'
FINISH = "    output_finish();\n"


def prepare(directory, fixture):
    start = '#include <string.h>\n'
    stop = '    return 0;\n}'
    require(fixture.count(start) == fixture.count(stop) == 1 and
            INCLUDE not in fixture and FINISH not in fixture, "review output observer placement")
    text = fixture.replace(start, start+INCLUDE).replace(stop, FINISH+stop)
    require(text.replace(INCLUDE, "").replace(FINISH, "") == fixture, "changed output fixture")
    shutil.copyfile(HERE / "local_output_observe.c", directory / "local_output_observe.c")
    return text


def outputs(record):
    return (record["arena_bytes"], record["search_bytes"], record["reply_bytes"], *record["wire"])


def schedule(rows, record, reuse):
    """Predict LF completions. Owner and reply writes span other observation sites."""
    tags = bytearray(b"A" if reuse else b"")
    calls = zip(rows, record["phases"], record["timeline"][:35], record["probes"], record["reads"],
                record["calls"], record["fields"], strict=True)
    for row, lookup, marks, probes, reads, events, cells in calls:
        # Each lookup starts with a U in transfer.log. Entry image, both
        # caller arguments and the insert guard precede plain_begin.
        tags.extend(b"TL"*len(lookup) + b"TTTTP")
        params = 2 if row["op"] == "insert" else 1
        require(marks[4+params][0] == "S", "review search boundary")
        tags.extend(b"T"*params + b"P"*(3+2*len(probes)+len(reads)))
        tags.extend(b"T"*(len(marks)-4-params))
        tags.extend(b"R" + b"A"*(1+len(events)+len(cells)))
    require(len(record["timeline"]) == 36 and len(record["cleanup"]) == 1, "missing output cleanup")
    tags.extend(b"T"*len(record["timeline"][-1]) + b"A"*(1+len(record["cleanup"][0])))
    return bytes(tags)


def check(raw, expected, files):
    require(raw.endswith(b"\n"), "unterminated output journal")
    lines = raw[:-1].split(b"\n")
    require(all(len(line) > 1 for line in lines), "empty output record")
    require(bytes(line[0] for line in lines) == expected, "wrong output order")
    parts = {ch: bytearray() for ch in b"APRTL"}
    for line in lines:
        parts[line[0]].extend(line[1:] + b"\n")
    require(all(left == right for left, right in zip(parts.values(), files, strict=True)),
            "changed output bytes")


def observe(directory, rows, record, reuse):
    raw = (directory / "output.lines").read_bytes()
    expected = schedule(rows, record, reuse)
    files = outputs(record)
    check(raw, expected, files)
    # Exchange two adjacent completions from distinct channels. Their
    # projections to all five original files are unchanged by this edit.
    lines = raw.splitlines(keepends=True)
    for pair in (b"TL", b"TP", b"PT", b"TR", b"RA", b"AT"):
        i = expected.index(pair)
        changed = lines.copy()
        changed[i], changed[i+1] = changed[i+1], changed[i]
        swapped = b"".join(changed)
        check(swapped, expected[:i]+pair[::-1]+expected[i+2:], files)
        reject(swapped, expected, files, "wrong output order")
    reject(raw.replace(b"\n", b"\r\n", 1), expected, files, "changed output bytes")
    reject(raw[:-1], expected, files, "unterminated output journal")
    reject(raw+lines[-1], expected, files, "wrong output order")
    reject(b"".join(lines[1:]), expected, files, "wrong output order")
    record["output_lines"] = raw
    return len(expected)


def reject(raw, expected, files, message):
    try:
        check(raw, expected, files)
    except ValueError as exc:
        if str(exc) != message:
            raise
    else:
        raise ValueError("accepted altered write journal")
