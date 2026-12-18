"""Read each actual stdio submission back from its descriptor and compare it to the observer."""
from collections import Counter
from pathlib import Path
import shutil
import struct

import local_output
import local_submission_plan
from local_stream import compact
from retry_c import require

HERE = Path(__file__).resolve().parent
HEADER = struct.Struct("<BBBH")
FILES = b"APRTL"
WRITES = b"pstb"


def install(directory):
    """Intercept only the underlying library calls in the disposable observer."""
    path = directory / "local_output_observe.c"
    original = path.read_text()
    edits = [
        ("static FILE *output_open(", '#include "local_submission_observe.c"\n'),
        ("    const unsigned char *bytes = data;", "    save_submission(file, 'o', out->tag, data, count);\n"),
        ("static void output_finish(void)", "".join("#undef "+fn+"\n" for fn in
                                                   ("fopen", "fclose", "vfprintf", "fputs", "fputc", "fwrite"))),
        ("    OUTPUT_CHECK(fclose(journal) == 0);", "    readback_finish();\n"),
    ]
    text = original
    for site, probe in edits:
        require(text.count(site) == 1 and probe not in text, "review readback probe")
        text = text.replace(site, probe+site)
    erased = text
    for site, probe in reversed(edits):
        erased = erased.replace(probe+site, site)
    require(erased == original, "readback changed observer")
    path.write_text(text)
    shutil.copyfile(HERE / "local_submission_observe.c", directory / "local_submission_observe.c")


def entries(raw):
    offset = 0
    while offset < len(raw):
        require(len(raw)-offset >= HEADER.size, "short submission header")
        op, fd, tag, count = HEADER.unpack_from(raw, offset)
        offset += HEADER.size
        require(count <= 4096 and count <= len(raw)-offset, "short or oversized submission")
        yield op, fd, tag, raw[offset:offset+count]
        offset += count


def check(raw, files, journal):
    # Track open descriptors independently of the observer's FILE * table.
    # The route proof uses 0 and 1 for standard error and standard output.
    live = {2: ord("A"), 1: ord("R")}
    opened = set()
    pending = {d: bytearray() for d in FILES}
    totals = {d: bytearray() for d in FILES}
    completed = bytearray()
    stream = entries(raw)
    counts = Counter()
    words = []
    for op, fd, d, data in stream:
        require(d in FILES and fd != 0, "unknown destination")
        counts[chr(op)] += 1
        if op in b"wa":
            require(not data and fd > 2 and fd not in live and d not in live.values(), "aliased open")
            require((op == ord("w")) == (d not in opened and d != ord("T")), "wrong open mode")
            live[fd] = d
            opened.add(d)
            code = int(op == ord("a"))
        else:
            require(live.get(fd) == d, "wrong descriptor")
            if op == ord("c"):
                require(not data and fd > 2 and not pending[d], "bad close")
                del live[fd]
                code = 3
            else:
                require(op in WRITES and (op != ord("t") or len(data) == 1), "unexpected write")
                require(b"\n" not in data[:-1], "interior LF in submission")
                require(next(stream, None) == (ord("o"), fd, d, data), "observer disagrees with readback")
                totals[d].extend(data)
                for b in data:
                    pending[d].append(b)
                    if b == 10:
                        completed.append(d)
                        completed.extend(pending[d])
                        pending[d].clear()
                code = 2
        handle = 0 if fd == 2 else fd
        words.append(code + 4*(d + 256*handle))
    require(len(live) == 2 and opened == set(b"PLT") and not any(pending.values()), "incomplete capture")
    require(tuple(totals.values()) == files, "unaccounted file bytes")
    require(completed == journal, "unaccounted completion order")
    return words, counts


def prefixes(rows, owners):
    """Model the caller's four points where an unfinished line can be interrupted."""
    for i, (row, owner) in enumerate(zip(rows, owners["calls"], strict=True), 1):
        # record_inputs runs before lookup. record_reply precedes the
        # caller's conditional key release. Both leave the owner line open.
        keys = ("key", "value", "request", "grant", "error", "previous")
        for anchor, fields in (((b"TU", i, b"Q"), keys[:2]), ((b"TG", i, b"10"), keys)):
            yield anchor, ord("A"), compact({k: owner[k] for k in fields})[:-1]
        # The test for a hit follows the reply prefix. On a hit the
        # caller prints even an empty value before dropping its vector.
        requests = [owner["request"]] if owner["request"] else []
        reply = compact(dict(attempts=row["attempts"], requests=requests, reply=row["reply"]))
        prefix = reply[:-1] + b',"previous":'
        yield (b"TG", i, b"11"), ord("R"), prefix
        if row["previous"] is not None:
            yield (b"TL", i, b"41"), ord("R"), prefix + compact(row["previous"])


def byte_order(journal, rows, owners):
    """Predict the destination of every byte independently of the submission log."""
    cuts = iter(prefixes(rows, owners))
    cut = next(cuts, None)
    pending = {}
    tags = bytearray()
    for line in journal.splitlines(keepends=True):
        if cut and line.startswith((b"TU ", b"TG ", b"TL ")):
            fields = line.split()
            anchor, tag, prefix = cut
            if (fields[0], int(fields[1]), fields[3]) == anchor:
                old = pending.get(tag, b"")
                require(prefix.startswith(old) and len(prefix) > len(old), "invalid unfinished line")
                tags.extend(bytes([tag]) * (len(prefix)-len(old)))
                pending[tag] = prefix
                cut = next(cuts, None)
        sent = pending.pop(line[0], b"")
        require(line[1:].startswith(sent), "wrong caller prefix")
        tags.extend(line[:1] * (len(line)-1-len(sent)))
    require(cut is None and not pending, "unfinished caller plan")
    return bytes(tags)


def check_order(raw, expected):
    # File projections already fix the bytes within each destination.
    tags = b"".join(bytes([d])*len(data) for op, _, d, data in entries(raw) if op in WRITES)
    check_destinations(tags, expected)


def check_destinations(tags, expected):
    require(tags == expected, "wrong submission order")


def attach(directory, record, name, rows, owners):
    raw = (directory / "submissions.bin").read_bytes()
    files = local_output.outputs(record)
    words, counts = check(raw, files, record["output_lines"])
    local_submission_plan.check(raw, files)
    check_order(raw, byte_order(record["output_lines"], rows, owners))
    extra = int(name == "Reuse")
    require(counts == {"w": 2, "a": 1591, "c": 1593, "p": 5066+extra, "s": 954, "t": 3839},
            "review stdio operation counts")
    record["submissions"] = raw
    print(name, "checked", len(words), "stdio operations", dict(sorted(counts.items())), flush=True)


if __name__ == "__main__":
    import argparse
    import local_guard_capture

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--history", required=True, type=Path)
    parser.add_argument("--sanitize", action="store_true")
    args = parser.parse_args()
    local_guard_capture.capture(args.history, args.sanitize, readback=True)
