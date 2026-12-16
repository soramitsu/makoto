"""Compare the projected C dispatch cases with calls recorded in instrumented C."""
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import tempfile

from dispatch_c import EDITS, INSERT, REMOVE
from get_allocation import require
from wide_reserve import PROCESS


# Name, query byte, append answer (insertion only), observed calls and result.
# The zero descriptor is printed as -1, distinct from an absent old value.
CASES = (
    ("insert", 67, 1, "replace 3 1 dropKey 67 prior 3"),
    ("insert", 79, 1, "append 3 1 absent"),
    ("insert", 79, 0, "append 3 0 error"),
    ("remove", 67, None, "erase 3 1 dropPair 67 -1 prior 3"),
    ("remove", 79, None, "absent"),
    ("missed", 67, 1, "append 3 1 absent"),
    ("redirected", 67, 1, "replace 1 1 dropKey 67 prior 12"),
    ("wrongReturn", 67, 1, "replace 3 1 dropKey 67 prior 7"),
    ("keptKey", 67, 1, "replace 3 1 prior 3"),
    ("wrongAppend", 79, 0, "append 1 0 error"),
    ("reversed", 79, 0, "append 3 0 absent"),
    ("reversed", 79, 1, "append 3 1 error"),
    ("wrongErase", 67, None, "erase 3 3 dropPair 75 -1 prior 5"),
    ("stale", 67, None, "erase 3 1 dropPair 67 3 prior 3"),
    ("lostValue", 67, None, "erase 3 1 dropPair 67 -1 prior -1"),
    ("keptPair", 67, None, "erase 3 1 prior 3"),
)


def render(raw: bytes):
    require(sha256(raw).hexdigest() == PROCESS, "review changed C before observing public callers")
    source = raw.decode("ascii")
    programs = {}
    for name, fn, old, new in (("insert", INSERT, None, None), ("remove", REMOVE, None, None), *EDITS):
        require(name not in programs and re.fullmatch(r"[a-zA-Z]\w*", name), "invalid caller name")
        require(fn in (INSERT, REMOVE) and source.count(fn + " {\n") == 1, "wrong C dispatch caller")
        start = source.index(fn + " {\n")
        code = source[start:source.index("\n}\n", start) + 2]
        if old is not None:
            require(code.count(old) == 1 and old != new, f"review dispatch edit {name}")
            code = code.replace(old, new)
        symbol = "mk_fn22" if fn == INSERT else "mk_fn24"
        programs[name] = fn, code.replace(symbol, f"observe_{name}", 1)

    require(len(CASES) == len({case[:3] for case in CASES}) == 16, "changed dispatch case coverage")
    require(set(programs) == {case[0] for case in CASES}, "missing dispatch case")
    calls = []
    for name, key, ok, _ in CASES:
        insert = programs[name][0] == INSERT
        require((ok in (0, 1) if insert else ok is None), f"wrong dispatch arguments for {name}")
        method = "insert_case" if insert else "remove_case"
        args = f"{key}, {ok}" if insert else str(key)
        calls.append(f'    {method}("{name}", observe_{name}, {args});')
    template = Path(__file__).with_name("dispatch_observe.c").read_text(encoding="utf-8")
    for marker, value in (("/* @BODIES@ */", "\n".join(code for _, code in programs.values())),
                          ("/* @CASES@ */", "\n".join(calls))):
        require(template.count(marker) == 1, f"wrong dispatch observer marker {marker}")
        template = template.replace(marker, value)
    return template


def check(process: Path, sanitize: bool):
    raw = process.read_bytes()
    harness = render(raw)
    with tempfile.TemporaryDirectory(prefix="table-dispatch-") as tmp:
        directory = Path(tmp)
        (directory / "process.c").write_bytes(raw)
        (directory / "observe.c").write_text(harness, encoding="utf-8")
        # The lostValue edit deliberately leaves the saved descriptor unread.
        flags = ["cc", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-Wno-unused-variable"]
        if sanitize:
            flags += ["-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-fno-omit-frame-pointer"]
        subprocess.run([*flags, "observe.c", "-o", "observe"], cwd=directory, check=True)
        run = subprocess.run([directory / "observe"], cwd=directory, text=True, capture_output=True)
        require(not run.returncode and not run.stderr, f"C dispatch observer failed: {run.stderr}")
        expected = "".join(f"{name} {outcome}\n" for name, _, _, outcome in CASES)
        require(run.stdout == expected, f"changed C dispatch trace:\n{run.stdout}")
    print(f"Matched {len(CASES)} caller traces including all {len(EDITS)} C dispatch edits.", flush=True)
