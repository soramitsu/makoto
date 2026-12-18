"""Perturb the observer inside a line, where the five file checks alone cannot see it."""
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory, TemporaryFile

import local_output
import local_submission_capture as readback
import local_submission_plan
from retry_c import require


SOURCE = r'''
#define _POSIX_C_SOURCE 200809L
#include "local_output_observe.c"
int main(void) {
    FILE *plain = fopen("plain.search", "w");
    FILE *transfer = fopen("transfer.log", "a");
    FILE *lookup = fopen("lookup.log", "w");
    int i = 0;
    printf("a%d", ++i);
    fprintf(plain, "b%d", ++i);
    if (i != 2) return 2;
    fputs("c\n", stderr);
    fwrite("x\0\n", 1, 3, transfer);
    putchar('\n');
    fputc('\n', plain);
    fputs("e\n", lookup);
    fclose(plain);
    fclose(transfer);
    fclose(lookup);
    lookup = fopen("lookup.log", "a");
    fputs("f\n", lookup);
    fclose(lookup);
    output_finish();
    return 0;
}
'''

SITE = "    output_record(file, text, (size_t)n);"
# These changes leave even the tagged journal identical. Each original
# payload is delivered once in total, but different calls account for it.
EDITS = {
    "split": """    output_record(file, text, 1);
    output_record(file, text+1, (size_t)n-1);""",
    "extra": """    output_record(file, text, (size_t)n);
    output_record(file, text, 0);""",
    "delayed": """    if (file != stdout) {
        output_record(file, text, (size_t)n);
        output_record(stdout, "a1", 2);
    }""",
}
EXPECTED = (b"c\n", b"b2\n", b"a1\n", b"x\0\n", b"e\nf\n")
JOURNAL = b"Ac\nTx\0\nRa1\nPb2\nLe\nLf\n"


def reject(raw, message):
    try:
        readback.check(raw, EXPECTED, JOURNAL)
    except ValueError as exc:
        if str(exc) != message:
            raise
    else:
        raise ValueError("accepted altered submission")


def binary_controls(raw):
    events = list(readback.entries(raw))
    i = next(j for j, event in enumerate(events) if event[0] == ord("o"))
    op, fd, tag, data = events[i]
    require(data == b"a1", "review first fragment")

    def render(entries):
        return b"".join(readback.HEADER.pack(o, h, d, len(bs)) + bs for o, h, d, bs in entries)

    require(render(events) == raw, "binary controls lost data")
    for change in ((op, fd, tag, b"a2"), (op, fd, ord("A"), data), (op, 2, tag, data)):
        reject(render(events[:i]+[change]+events[i+1:]), "observer disagrees with readback")
    reject(render(events[:i]+events[i+1:]), "observer disagrees with readback")
    reject(render(events[:i-1]+events[i:]), "unexpected write")
    reject(raw[:-1], "short submission header")
    reject(raw[:-5], "incomplete capture")
    reject(raw+raw[:5], "wrong open mode")
    reject(raw[:5]+raw, "aliased open")
    reject(bytes([ord("a")])+raw[1:], "wrong open mode")
    reject(render(events+events[-1:]), "wrong descriptor")
    # Consistent forged bytes still have to agree with the delivered files.
    bad = [(o, h, d, b"a2" if bs == data else bs) for o, h, d, bs in events]
    reject(render(bad), "unaccounted file bytes")


def check(sanitize):
    flags = ["cc", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror"]
    if sanitize:
        flags += ["-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-fno-omit-frame-pointer"]
    with TemporaryDirectory(prefix="submission-controls-") as tmp:
        work = Path(tmp)
        observer = work / "local_output_observe.c"
        shutil.copyfile(readback.HERE / observer.name, observer)
        readback.install(work)
        original = observer.read_text()
        require(original.count(SITE) == 1, "review formatted submission")
        (work / "main.c").write_text(SOURCE)
        for name, text in {"original": SITE, **EDITS}.items():
            for path in ("plain.search", "lookup.log", "transfer.log", "submissions.bin", "output.lines"):
                (work / path).unlink(missing_ok=True)
            observer.write_text(original.replace(SITE, text))
            subprocess.run([*flags, "main.c", "-o", "control"], cwd=work, check=True)
            with TemporaryFile(dir=work) as out, TemporaryFile(dir=work) as err:
                subprocess.run(["./control"], stdout=out, stderr=err, cwd=work, check=True)
                out.seek(0)
                err.seek(0)
                files = (err.read(), (work / "plain.search").read_bytes(), out.read(),
                         (work / "transfer.log").read_bytes(), (work / "lookup.log").read_bytes())
            raw = (work / "submissions.bin").read_bytes()
            journal = (work / "output.lines").read_bytes()
            require(files == EXPECTED and journal == JOURNAL, "changed projections in "+name)
            local_output.check(journal, b"ATRPLL", files)
            if name == "original":
                readback.check(raw, files, journal)
                binary_controls(raw)
            else:
                reject(raw, "unexpected write" if name == "extra" else "observer disagrees with readback")
    mode = "ASan and UBSan" if sanitize else "ordinary C"
    print(f"Checked {mode} submissions including an embedded zero. Rejected 12 binary edits "
          f"and {len(EDITS)} changed C traces preserving all files and the journal.", flush=True)


def reordered_c(history, sanitize):
    """Move record_inputs past lookup. The journal still has the predicted LF order."""
    import arena_capture
    import local_guard_capture as guard
    import table_cases_c

    rows, owners = arena_capture.inputs(history)
    commands = table_cases_c.inputs(rows).splitlines()[1:]
    with TemporaryDirectory(prefix="submission-order-") as tmp:
        work = Path(tmp)
        source, fixture = guard.prepare(work, history)
        guard.install(work, guard.instrument(source), fixture)
        readback.install(work)
        caller = work / "table_cases.c"
        text = caller.read_text()
        inputs = "#ifdef CAPTURE_PAYLOADS\n        record_inputs(key.f0, insert, value);\n#endif\n"
        after = "        request = bucket_id = 0;\n"
        require(text.count(inputs) == text.count(after) == 1 and
                text.index(inputs) < text.index("        lookup_end(") < text.index(after),
                "review input record placement")
        caller.write_text(text.replace(inputs, "").replace(after, inputs+after))
        arena_capture.build(work, sanitize, False, True)
        record, _, _, _, marks, guards = guard.observe(
            work, rows, owners, commands, "System", limits=True, readback=True)
        guard.decode(rows, owners, record, marks, guards)
        local_output.observe(work, rows, record, False)
        raw = (work / "submissions.bin").read_bytes()
        journal = record["output_lines"]
        readback.check(raw, local_output.outputs(record), journal)
        local_submission_plan.check(raw, local_output.outputs(record))
        expected = readback.byte_order(journal, rows, owners)
        try:
            readback.check_order(raw, expected)
        except ValueError as exc:
            if str(exc) != "wrong submission order":
                raise
        else:
            raise ValueError("accepted delayed C input records")
    print("Rejected 35 delayed input prefixes with matching readbacks, files and LF schedule.", flush=True)


def crossings(name, raw, expected):
    """Swap adjacent writes to distinct files in the byte schedule, leaving every LF in order."""
    writes = [(d, data) for op, _, d, data in readback.entries(raw) if op in readback.WRITES]
    readback.check_order(raw, expected)
    pos = count = unfinished = 0
    for (a, left), (b, right) in zip(writes, writes[1:]):
        if a != b:
            require(left and right and not right.endswith(b"\n"), "review cross-file writes")
            end = pos + len(left) + len(right)
            changed = expected[:pos] + bytes([b])*len(right) + bytes([a])*len(left) + expected[end:]
            try:
                readback.check_destinations(changed, expected)
            except ValueError as exc:
                if str(exc) != "wrong submission order":
                    raise
            else:
                raise ValueError("accepted reordered fragments")
            unfinished += int(not left.endswith(b"\n"))
            count += 1
        pos += len(left)
    require((count, unfinished) == (1177, 121), "review submission crossings")
    print(name, "rejected", count, "cross-file swaps including", unfinished, "within unfinished lines.", flush=True)
    return count, unfinished


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--history", type=Path, help="also delay input records in the real caller")
    parser.add_argument("--all-swaps", action="store_true", help="swap every adjacent cross-file write")
    args = parser.parse_args()
    if args.all_swaps and not args.history:
        parser.error("--all-swaps requires --history")
    for sanitize in (False, True):
        check(sanitize)
        if args.history:
            reordered_c(args.history, sanitize)
        if args.all_swaps:
            import arena_capture
            import local_guard_capture
            rows, owners = arena_capture.inputs(args.history)
            for name, record in local_guard_capture.capture(args.history, sanitize, readback=True).items():
                tested = local_submission_plan.controls(record["submissions"], local_output.outputs(record))
                print(name, "rejected", tested, "changes to primitives and call boundaries.", flush=True)
                crossings(name, record["submissions"], readback.byte_order(record["output_lines"], rows, owners))
