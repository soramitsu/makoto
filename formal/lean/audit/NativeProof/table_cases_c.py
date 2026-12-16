"""Replay direct public map commands in generated C and check buffer transfers."""
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

from retry_c import exact, require
from wide_reserve import PROCESS

OUTPUT = ("attempts", "reply", "previous", "buckets", "capacity")
# The fixed collision schedule first fills four buckets, then grows one
# chain through 2, 4 and 8 slots. Calls here are numbered from one.
REQUESTS = {2: 48, 3: 48, 5: 48, 6: 48, 7: 48, 8: 48, 9: 96, 10: 96,
            11: 192, 12: 192, 14: 384, 15: 384}


def inputs(rows):
    require(type(rows) is list and len(rows) == 35, "expected 35 direct table calls")
    lines = [str(len(rows))]
    for i, row in enumerate(rows, 1):
        require(type(row) is dict and set(row) == {*OUTPUT, "op", "key", "value", "fail_at"},
                f"unexpected table fields at {i}")
        fail = row["fail_at"]
        require(type(fail) is int and 0 <= fail <= 2, f"bad table denial index at {i}")
        insert = row["op"] == "insert"
        require((insert or row["op"] == "remove") and insert == (row["value"] is not None),
                f"bad table operation at {i}")
        cmd = [int(insert), fail]
        for field in ("key", "value") if insert else ("key",):
            data = row[field]
            require(type(data) is list and len(data) <= 8 and all(type(x) is int and 0 <= x < 256 for x in data),
                    f"bad table {field} at {i}")
            cmd.extend([len(data), *data])
        bytes(row["key"]).decode("utf-8")
        lines.append(" ".join(map(str, cmd)))
    return "\n".join(lines) + "\n"


def compare(rows, lines):
    requests = []
    for i, (row, line) in enumerate(zip(rows, lines, strict=True), 1):
        actual = json.loads(line)
        require(type(actual) is dict and set(actual) == {*OUTPUT, "requests"}, f"bad C table record at {i}")
        for field in OUTPUT:
            require(exact(actual[field], row[field]), f"table C and Core differ at {i} in {field}")
        sizes = actual["requests"]
        require(exact(sizes, [REQUESTS[i]] if i in REQUESTS else []), f"wrong table request at {i}")
        requests.append(sizes)
    return requests


def observation_controls(rows, lines):
    # A present empty vector differs from a missing vector. JSON true
    # must also differ from the integer 1, even inside a nested snapshot.
    controls = [
        (1, "previous", []), (2, "attempts", True), (2, "reply", "ok"),
        (3, "capacity", [True, 0, 0, 0]), (4, "previous", None),
        (8, "requests", [96]), (13, "requests", [48]),
        (18, "previous", [120, 121]), (22, "buckets", rows[20]["buckets"]),
    ]
    for i, field, replacement in controls:
        changed = lines.copy()
        actual = json.loads(changed[i-1])
        require(not exact(actual[field], replacement), f"ineffective {field} control")
        actual[field] = replacement
        changed[i-1] = json.dumps(actual)
        message = f"wrong table request at {i}" if field == "requests" else f"table C and Core differ at {i} in {field}"
        try:
            compare(rows, changed)
        except ValueError as exc:
            if str(exc) != message:
                raise
        else:
            raise ValueError(f"accepted changed {field} at {i}")


# Fail at the first observable ownership discrepancy. Empty keys and
# values have no buffer, so the first missed drop may be unobservable.
MUTATIONS = [
    (b"mk_drop_mk_s6(&(v1));", b"(void)v1;", 7, "blocks[i].claimed"),
    (b"mk_drop_mk_s5(&(v1));", b"(void)v1;", 16, "blocks[i].claimed"),
    (b"mk_drop_mk_s6(&(v10));", b"(void)v10;", 22, "blocks[i].claimed"),
    (b"UINT64_C(1), sizeof(mk_s6),", b"UINT64_C(2), sizeof(mk_s6),", 2,
     "request == (grows ? next_cap * sizeof(mk_s6) : 0)"),
    (b"(*v0).f1 = v1;\n        v4 = previous;", b"(*v0).f1 = v1;\n        (void)previous; v4 = v1;", 4,
     "!v.len && !v.ptr"),
]


def check(process: Path, rows: list, sanitize: bool) -> list[list[int]]:
    raw = process.read_bytes()
    require(hashlib.sha256(raw).hexdigest() == PROCESS, "review changed process C before direct table replay")
    data = inputs(rows)
    with tempfile.TemporaryDirectory(prefix="direct-table-") as tmp:
        work = Path(tmp)
        harness = work / "table_cases.c"
        shutil.copyfile(Path(__file__).with_name(harness.name), harness)

        def execute(source, sanitized=False):
            (work / "process.c").write_bytes(source)
            flags = ["cc", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror"]
            if sanitized:
                flags += ["-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-fno-omit-frame-pointer"]
            subprocess.run([*flags, harness.name, "-o", "table"], cwd=work, check=True)
            return subprocess.run([work / "table"], cwd=work, input=data, text=True, capture_output=True)

        run = execute(raw, sanitize)
        require(not run.returncode and not run.stderr, f"direct table replay failed: {run.stderr}")
        lines = run.stdout.splitlines()
        sizes = compare(rows, lines)
        observation_controls(rows, lines)
        source = harness.read_text(encoding="utf-8").splitlines()
        for before, after, i, invariant in MUTATIONS:
            require(raw.count(before) == 1, f"review changed table path {before!r}")
            site, = (n for n, line in enumerate(source, 1) if line.strip() == f"CHECK({invariant});")
            changed = execute(raw.replace(before, after))
            message = f"table call {i} line {site}: {invariant}\n"
            require(changed.returncode == 1 and changed.stderr == message
                    and changed.stdout.splitlines()[:i-1] == lines[:i-1],
                    f"missing table counterexample for {before!r}: {changed.stderr}")
        return sizes
