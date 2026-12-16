"""Replay the thirteen SearchC operand counterexamples in compiled C."""
from hashlib import sha256
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from get_allocation import require
import search_c
from wide_reserve import PROCESS


def variants(source):
    baseline, sites = search_c.project(source)
    definition = re.compile(r"^static \w+ mk_fn(\d+)\([^\n()]*\) \{.*?^}", re.M | re.S)
    definitions = []
    require(len(sites) == 13, "review search controls")
    for name, (start, end) in sites.items():
        before, after = search_c.FIELDS[name]
        require(source[start:end] == before, f"changed baseline for {name}")
        edited = source[:start] + after + source[end:]
        changed, _ = search_c.project(edited)
        require(changed != baseline, f"ineffective search edit {name}")
        bodies = {m[1]: m for m in definition.finditer(edited)}
        fn, = (n for n, m in bodies.items() if m.start() <= start < m.end())
        # Test changed accessors through the hash loop. Rename both the
        # accessor and its caller, leaving unrelated helpers untouched.
        functions = [fn, "25"] if fn in ("33", "38") else [fn]
        code = "\n".join(bodies[n][0] for n in functions)
        for n in functions:
            code = code.replace(f"mk_fn{n}(", f"{name}_{n}(")
        definitions.append(code)
    return "\n".join(definitions) + "\n"


def check(process: Path, sanitize: bool):
    raw = process.read_bytes()
    require(sha256(raw).hexdigest() == PROCESS, "review changed process C before search replay")
    with tempfile.TemporaryDirectory(prefix="search-controls-") as tmp:
        work = Path(tmp)
        (work / "process.c").write_bytes(raw)
        (work / "variants.h").write_text(variants(raw.decode("ascii")), encoding="ascii")
        harness = Path(__file__).with_name("search_observe.c")
        shutil.copyfile(harness, work / harness.name)
        flags = ["cc", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror"]
        if sanitize:
            flags += ["-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-fno-omit-frame-pointer"]
        subprocess.run([*flags, harness.name, "-o", "search"], cwd=work, check=True)
        run = subprocess.run([work / "search"], cwd=work, capture_output=True, text=True)
        require(not run.returncode and not run.stdout and not run.stderr, f"search control failed: {run.stderr}")
    mode = "ASan and UBSan" if sanitize else "ordinary C"
    print(f"Matched {len(search_c.FIELDS)} changed search operands with {mode}.", flush=True)
