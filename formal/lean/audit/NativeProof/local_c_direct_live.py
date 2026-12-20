"""Compile and run the two C variants. This is a separate check from the Lean derivation."""
import argparse
import hashlib
from pathlib import Path
import shutil
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory, TemporaryFile

import arena_capture
import local_guard_capture as guards
import local_output
import local_stream
import local_submission_capture
import local_submission_plan
import local_wire
import table_cases_c
from retry_c import require


# NativeProof.LocalCCleanup.Cases.casesToCheck. These are byte vectors,
# including a key that is outside the fixed history's UTF-8 input format.
REFUSALS = (
    ([], []), ([0], []), ([], [255]), ([0], [0]),
    ([0, 255, 1, 2, 3, 4, 5, 6], [0, 1, 2, 3, 4, 5, 6, 255]),
)


def refusal_transfers(raw, key, events, owners):
    """Check the exact transfer suffix from failed growth through the caller's last guard."""
    tick = len(events) // 2
    blocks = [events[owner-1][2:] if owner else (0, 0) for owner in owners]
    vectors = [struct.pack("<QQQ", address, size, size).hex() for address, size in blocks]
    pair = "".join(vectors)
    empty = "00"*96
    table = saved = None
    records = local_wire._records(raw, 1)
    # Recover the two stack addresses while the objects are live, before the W marker.
    for tag, _, clock, fields in records:
        require(clock == tick, "wrong first-refusal transfer clock")
        if tag == b"U":
            require(fields in ([b"Q"], [b"H"], [b"B"], [b"E"]), "unexpected lookup marker")
            continue
        require(local_wire._transfer(tag, fields), "malformed first-refusal transfer")
        require(tag in (b"B", b"L", b"S", b"G", b"W"), "unexpected transfer before refusal")
        if tag == b"B":
            require(table is None and fields[1] == empty.encode("ascii"), "wrong refusal entry image")
            table = int(fields[0])
        elif tag == b"L" and fields[0] == b"7":
            require(saved is None and fields[3] == pair.encode("ascii"), "wrong pair before refusal")
            saved = int(fields[1])
        elif tag == b"W":
            require(table and saved, "missing refusal entry table or pair")
            slot = 0
            for byte in key:
                slot = (3*slot + byte) % 4
            require(list(map(int, fields)) == [1, table + 24*slot, 0, 0], "wrong failed growth word")
            break
    else:
        raise ValueError("missing failed growth word")

    def expect(tag, site, *fields):
        payload = [str(x).encode("ascii") for x in (site, *fields)]
        require(next(records, None) == (tag, 1, tick, payload),
                f"wrong refusal {tag.decode('ascii')} record at clock {tick}")

    expect(b"L", 8, saved, 48, pair)
    expect(b"G", 4, 1)
    expect(b"L", 39, saved, 48, pair)
    expect(b"L", 40, saved, 24, vectors[0])
    for i, (address, size) in enumerate(blocks):
        expect(b"L", 41, saved + 24*i, 24, vectors[i])
        expect(b"D", 41, size, 0, int(bool(size)))
        if size:
            expect(b"F", 1, address, size, 1)
            tick += 1
    require(tick == len(events), "wrong first-refusal release count")
    for site in range(5, 10):
        expect(b"G", site, int(site < 7))
    expect(b"E", table, empty)
    expect(b"G", 10, 0)
    expect(b"G", 11, 0)
    require(next(records, None) is None, "extra first-refusal transfer")


def refusal_rows(grants):
    """Predict the three JSON records from the command's input ownership."""
    (key_id, _), (value_id, _) = grants
    drops = [owner for owner, _ in grants if owner]
    buckets, zeros = [[], [], [], []], [0, 0, 0, 0]
    reply = dict(attempts=1, requests=[48], reply="error", previous=None, buckets=buckets, capacity=zeros)
    call = dict(key=key_id, value=value_id, request=48, grant=0, error=True, previous=None,
                inside=drops, caller=[], retired=[], buckets=buckets, storage=zeros)
    cleanup = dict(cleanup=[], payload_cleanup=[])
    return tuple(map(local_stream.compact, (reply, call, cleanup)))


def refusal_stdio(raw, files, journal, grants, addresses):
    """Compare individual calls, including private interruptions of unfinished lines."""
    # Bind descriptors, readbacks, observer copies and LF completions to all five files.
    local_submission_capture.check(raw, files, journal)
    actual = [(op, tag, data) for op, _, tag, data in local_submission_capture.entries(raw)
              if op != ord("o")]

    # The recipes receive predictions, never the process's JSON. Only the allocation
    # addresses vary between processes. Derive both A and F from the original grants.
    reply, call, cleanup = refusal_rows(grants)
    answer = [(op, ord("R"), bs) for op, bs in local_submission_plan.reply(reply)]
    owners = [(op, ord("A"), bs) for op, bs in local_submission_plan.arena(call)]
    final = [(op, ord("A"), bs) for op, bs in local_submission_plan.arena(cleanup)]
    live = [(owner, n) for owner, n in grants if owner]
    events = [(local_submission_plan.PRINTF, ord("A"), b"%s %d %d %d\n" % (kind, owner, ptr, n))
              for kind in (b"A", b"F") for (owner, n), ptr in zip(live, addresses, strict=True)]

    def guard(site):
        line = b"G 1 %d %d 0" % (len(events), site)
        return [(ord(op), ord("T"), data) for op, data in (("a", b""), ("p", line), ("t", b"\n"), ("c", b""))]

    # Two record_inputs calls precede lookup. record_reply, guard 10, the first
    # three printf calls, guard 11 and printf("null") lead directly into snapshot.
    # No live entry means no field writes. Final cleanup emits two empty arrays.
    snapshot = answer[4:] + owners[4:] + events
    require(len(snapshot) == 45 + 3*len(live), "review first-refusal snapshot recipe")
    suffix = owners[2:4] + guard(10) + answer[:3] + guard(11) + answer[3:4] + snapshot + final
    require(len(actual) >= 2 + len(suffix) and actual[:2] == owners[:2]
            and all(tag not in b"AR" for _, tag, _ in actual[2:-len(suffix)])
            and actual[-len(suffix):] == suffix, "wrong first-refusal stdio calls")
    return len(snapshot)


def refusal(directory, label, key, value):
    # The measured binary appends to transfer.log and reads back both standard streams.
    command = [1, 1, len(key), *key, len(value), *value]
    data = ("1\n" + " ".join(map(str, command)) + "\n").encode("ascii")
    with TemporaryDirectory(dir=directory) as tmp, TemporaryFile(dir=tmp) as out, TemporaryFile(dir=tmp) as err:
        result = subprocess.run([directory / "observe"], cwd=tmp, input=data, stdout=out, stderr=err)
        require(result.returncode == 0, f"first-refusal process exited with {result.returncode}")
        out.seek(0)
        err.seek(0)
        stdout, stderr = out.read(), err.read()
        key_id = int(bool(key))
        value_id = key_id + 1 if value else 0
        grants = [(key_id, len(key)), (value_id, len(value))]
        drops = [owner for owner, _ in grants if owner]
        reply, call, cleanup = refusal_rows(grants)
        require(stdout == reply + b"\n", "wrong first-refusal reply or table")
        _, (events, final), fields = local_stream.arena(stderr, [call, cleanup], False, True)
        require(fields == [[]] and not final, "unexpected fields or final cleanup after refusal")
        live = {}
        arena_capture.segment(live, events, grants, drops, None)
        require(not live, "first refusal leaked a payload")
        if label == "observed":
            path = Path(tmp)
            transfers = (path / "transfer.log").read_bytes()
            refusal_transfers(transfers, key, events, (key_id, value_id))
            files = (stderr, (path / "plain.search").read_bytes(), stdout,
                     transfers, (path / "lookup.log").read_bytes())
            addresses = [events[owner-1][2] for owner in drops]
            return refusal_stdio((path / "submissions.bin").read_bytes(), files,
                                 (path / "output.lines").read_bytes(), grants, addresses)
        return 0


def checked_files(path):
    return {p.name: p.read_bytes() for p in path.glob("*.c")}


def run(history, sources, *, first_refusal=False):
    require((history / "process.c").read_bytes() == (sources / "plain/process.c").read_bytes(),
            "wrong C input for this history")
    rows, owners = arena_capture.inputs(history)
    commands = table_cases_c.inputs(rows).splitlines()[1:]
    require(len(commands) == 35, "changed history")
    reference = None
    for sanitized in (False, True):
        with TemporaryDirectory(prefix="table-pair-") as tmp:
            base = Path(tmp)
            for label in ("plain", "observed"):
                source = sources / label
                directory = base / label
                shutil.copytree(source, directory)
                arena_capture.build(directory, sanitized, False, fields=True)
                if label == "plain":
                    record, _ = arena_capture.observe(directory, rows, owners, commands, 35, False,
                                                      fields=True, readback=True)
                else:
                    record, _, _, _, marks, decisions = guards.observe(
                        directory, rows, owners, commands, "System", limits=True, readback=True)
                    local_output.observe(directory, rows, record, False)
                    local_submission_capture.attach(directory, record, "System", rows, owners)
                    guards.decode(rows, owners, record, marks, decisions)
                require(checked_files(source) == checked_files(directory), "altered source")
                data = record["reply_bytes"]
                if reference is None:
                    reference = data
                require(len(data) == 5888 and data == reference, "changed reply")
                mode = "ASan/UBSan" if sanitized else "ordinary"
                print(mode, label,
                      len(commands), "commands", len(data), "reply bytes", hashlib.sha256(data).hexdigest())
                if first_refusal:
                    calls = 0
                    for i, (key, value) in enumerate(REFUSALS, 1):
                        try:
                            calls += refusal(directory, label, key, value)
                        except (ValueError, OSError) as exc:
                            raise ValueError(f"{mode} {label} first refusal {i}: {exc}") from exc
                    print(mode, label, len(REFUSALS), "single-row first refusals checked")
                    if label == "observed":
                        require(calls == 243, "review first-refusal snapshot calls")
                        print(mode, label, calls, "snapshot stdio calls checked")
    require("local_c_eval" not in sys.modules, "unexpected simulator dependency")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--history", required=True, type=Path)
    parser.add_argument("--sources", type=Path, help="archived directory containing plain and observed C")
    parser.add_argument("--first-refusal", action="store_true", help="also run five fresh one-row refusals")
    args = parser.parse_args()
    if args.sources is None:
        from local_c_direct import stage_c
        with TemporaryDirectory(prefix="live-c-") as tmp:
            stage_c(Path(tmp), args.history)
            run(args.history, Path(tmp), first_refusal=args.first_refusal)
    else:
        run(args.history, args.sources, first_refusal=args.first_refusal)
