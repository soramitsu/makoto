"""Exercise the line journal with interleaved writes and deliberate stdio mistakes."""
import argparse
from collections import Counter
from pathlib import Path
import shutil
import subprocess
import tempfile

import local_output
from retry_c import require

FIXTURE = r'''
#include "local_output_observe.c"

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    const char *edit = argv[1];
    if (!strcmp(edit, "path")) { fopen("unknown.log", "a"); return 2; }
    if (!strcmp(edit, "first")) { fopen("lookup.log", "a"); return 2; }
    if (!strcmp(edit, "standard")) { fclose(stdout); return 2; }
    FILE *p = fopen("plain.search", "w");
    FILE *l = fopen("lookup.log", "w");
    if (!strcmp(edit, "duplicate")) { fopen("plain.search", "a"); return 2; }
    if (!strcmp(edit, "fragment")) { fputc('!', l); fclose(l); return 2; }
    FILE *t = fopen("transfer.log", "a");

    // Begin two lines, finish three others first, then close the two lines.
    int count = 0;
    printf("a%d", ++count);
    fprintf(p, "b%d", ++count);
    if (count != 2) return 2;
    fputs("c\n", stderr);
    fwrite("x\ny\n", 2, 2, t);
    putchar('d');
    putchar('\n');
    fputc('e', l);
    fputc('\n', l);
    fputs("f\n", p);
    fclose(l);
    fclose(t);
    if (strcmp(edit, "unclosed")) fclose(p);

    l = fopen("lookup.log", !strcmp(edit, "truncate") ? "w" : "a");
    fputs("g\n", l);
    fclose(l);
    if (!strcmp(edit, "unfinished")) printf("!");
    if (!strcmp(edit, "format")) { printf("%5000s", "!"); return 2; }
    if (!strcmp(edit, "line")) {
        for (int i = 0; i < 4097; ++i) putchar('!');
        return 2;
    }
    if (!strcmp(edit, "journal")) {
        for (int i = 0; i < 140000; ++i) putchar('\n');
        return 2;
    }
    output_finish();
    return 0;
}
'''

EDITS = ("path", "first", "standard", "duplicate", "fragment", "unclosed", "truncate",
         "unfinished", "format", "line", "journal")


def check(sanitize):
    flags = ["cc", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror"]
    if sanitize:
        flags += ["-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-fno-omit-frame-pointer"]
    with tempfile.TemporaryDirectory(prefix="table-output-") as tmp:
        work = Path(tmp)
        shutil.copyfile(Path(__file__).with_name("local_output_observe.c"), work / "local_output_observe.c")
        (work / "controls.c").write_text(FIXTURE, encoding="ascii")
        subprocess.run([*flags, "controls.c", "-o", "controls"], cwd=work, check=True)
        journal = work / "output.lines"
        run = subprocess.run(["./controls", "valid"], cwd=work, capture_output=True, check=True)
        require(run.stdout == b"a1d\n" and run.stderr == b"c\n", "changed standard output")
        for name, expected in (("plain.search", b"b2f\n"), ("lookup.log", b"e\ng\n"), ("transfer.log", b"x\ny\n")):
            require((work / name).read_bytes() == expected, f"changed {name}")
        require(journal.read_bytes() == b"Ac\nTx\nTy\nRa1d\nLe\nPb2f\nLg\n", "wrong completion order")
        journal.unlink()
        for edit in EDITS:
            (work / "transfer.log").unlink(missing_ok=True)
            result = subprocess.run(["./controls", edit], cwd=work, capture_output=True)
            require(result.returncode == 1 and b"output observer line " in result.stderr and
                    b"Sanitizer" not in result.stderr and not journal.exists(), f"wrong rejection for {edit}")
    mode = "ASan and UBSan" if sanitize else "ordinary C"
    print(f"Checked all five destinations and seven completed lines with {mode}. "
          f"Rejected {len(EDITS)} output errors.", flush=True)


def reorder(history, sanitize):
    """Change two pairs of real C writes without changing the per-file record order."""
    import arena_capture
    import local_guard_capture as guard
    import plain_capture
    import table_cases_c
    import transfer_capture

    rows, owners = arena_capture.inputs(history)
    commands = table_cases_c.inputs(rows).splitlines()[1:]
    with tempfile.TemporaryDirectory(prefix="output-order-") as tmp:
        work = Path(tmp)
        source, fixture = guard.prepare(work, history)
        guard.install(work, guard.instrument(source), fixture)
        # Write the shared S marker before reporting the search result to
        # plain.search, both at the same tick and after the same query.
        process = work / "process.c"
        code = process.read_text()
        for variable in ("v5", "v6"):
            result = f"    plain_result({variable});{plain_capture.MARK}\n"
            shared = f"    transfer_search();{transfer_capture.MARK}\n"
            require(code.count(result+shared) == 1, "review search completion markers")
            code = code.replace(result+shared, shared+result)
        process.write_text(code)
        # Finish the owner line before the reply's closing bracket and LF.
        caller = work / "table_cases.c"
        text = caller.read_text()
        reply = "        snapshot(&table);\n"
        owner = "#ifdef CAPTURE_PAYLOADS\n        record_snapshot(&table);\n#endif\n"
        require(text.count(reply+owner) == 1, "review snapshot completion")
        caller.write_text(text.replace(reply+owner, owner+reply))
        arena_capture.build(work, sanitize, False, True)
        record, _, _, _, marks, guards = guard.observe(work, rows, owners, commands, "System", limits=True)
        guard.decode(rows, owners, record, marks, guards)
        raw = (work / "output.lines").read_bytes()
        files = local_output.outputs(record)
        normal = local_output.schedule(rows, record, False)
        # P immediately before T occurs at both the function entry and
        # the exit. Only the last P of each search moves.
        changed = normal.replace(b"PPT", b"PTP").replace(b"RA", b"AR")
        require(normal.count(b"PPT") == normal.count(b"RA") == 35, "wrong crossing count")
        local_output.check(raw, changed, files)
        local_output.reject(raw, normal, files, "wrong output order")
    mode = "ASan and UBSan" if sanitize else "ordinary C"
    print(f"All five projections matched with {mode}. Rejected 35 early search markers "
          "and 35 early owner records in the changed C execution.", flush=True)


def crossings(name, record):
    """Exchange every adjacent pair of lines sent to distinct files."""
    # capture already compared the original order to the schedule for this run.
    raw = record["output_lines"]
    files = local_output.outputs(record)
    lines = raw.splitlines(keepends=True)
    tags = bytes(line[0] for line in lines)
    local_output.check(raw, tags, files)
    counts = Counter()
    for i, (a, b) in enumerate(zip(tags, tags[1:])):
        if a == b:
            continue
        counts[chr(a)+chr(b)] += 1
        lines[i], lines[i+1] = lines[i+1], lines[i]
        changed = b"".join(lines)
        lines[i], lines[i+1] = lines[i+1], lines[i]
        local_output.check(changed, tags[:i]+bytes([b, a])+tags[i+2:], files)
        local_output.reject(changed, tags, files, "wrong output order")
    require(counts == dict(TL=379, LT=379, TP=70, PT=70, TR=35, RA=35,
                           AT=35+int(name == "Reuse"), TA=1), "review crossing counts")
    print(name, len(tags), "lines,", len(raw), "bytes. Preserved all files and rejected",
          counts.total(), "swaps.", dict(sorted(counts.items())), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--history", type=Path, help="also exercise two reordered C write sites per call")
    parser.add_argument("--all-swaps", action="store_true",
                        help="test every cross-file adjacency in six fresh captures")
    args = parser.parse_args()
    if args.all_swaps and not args.history:
        parser.error("--all-swaps requires --history")
    for sanitize in (False, True):
        check(sanitize)
        if args.history:
            reorder(args.history, sanitize)
        if args.all_swaps:
            import local_guard_capture
            for name, record in local_guard_capture.capture(args.history, sanitize).items():
                crossings(name, record)
