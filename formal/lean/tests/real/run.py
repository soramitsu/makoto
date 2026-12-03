"""Real-goal regression harness for the producer portfolio.

Compiles the Ukehi golden modules (`crates/ukehi/tests/golden/<program>/{Defs,Goals}.lean`)
under the three fixed frontend options of A1 §1, elaborates the exact producer wrapper of
A1 §8.7 for every goal, and compares the outcome with `tests/real/expected.txt`:

* `auto`   — `ukehi_auto` closes the goal, and the evidence passes the audit; a model
             script stored for it must close it too;
* `script` — `ukehi_auto` leaves it open, and the stored package-format script in
             `tests/real/proofs/<program>/<module>/<item>.proof` closes it (audited);
* `open`   — `ukehi_auto` leaves it open, and `tests/real/refute/<program>.lean`
             proves the negation of the goal, so no evidence for it can exist.

A program whose definitions Lean refuses (`<program> Defs rejected`) must fail admission
with the `makoto_decreasing` diagnostic. Its goals do not mention the definitions; they are
then elaborated against the empty `Defs` module of A1 §1.

Usage (from `formal/lean`, after `lake build`):

    lake env python3 tests/real/run.py [--golden DIR] [--program NAME]... [--goal N]...
                                       [--jobs N] [--no-audit] [--record FILE]

The golden directory defaults to `../../crates/ukehi/tests/golden`; when it is absent the
harness prints a message and exits successfully. Scratch files live in `.lake/real/`.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
APPENDIX = (ROOT / "../../kotowari/A1-logic-encoding.md").read_bytes()
AUDIT = (ROOT / "tests/audit.lean.in").read_text(encoding="utf-8")
DEFAULT_GOLDEN = ROOT / "../../crates/ukehi/tests/golden"
EXPECTED = HERE / "expected.txt"
PROOFS = HERE / "proofs"
REFUTE = HERE / "refute"
SCRATCH = ROOT / ".lake/real"
TIMEOUT = 900
OPEN_MARKERS = ("ukehi_auto left open goal", "ukehi_auto exhausted its search budget")
REJECTED_MARKER = "makoto_decreasing could not establish a raw source decrease"


def frontend_options():
    section = APPENDIX.split(b"fixed frontend options", 1)[1].split(b"set by the driver", 1)[0]
    return [f"-D{name}={value}" for name, value in re.findall(r"([\w.]+) := (\w+)", section.decode())]


FIXED = frontend_options()


def normalize_script(text):
    lines = text.replace("\r\n", "\n").split("\n")
    while lines and all(c in " \t" for c in lines[-1]):
        lines.pop()
    return "\n".join(lines)


def wrapper(goal, script):
    """The A1 §8.7 producer wrapper, exactly as Ukehi's `wrapper` renders it."""
    out = ("import Makoto.Proof.Auto\nimport MakotoPkg.Defs\nimport MakotoPkg.Goals\n"
           f"theorem MakotoEvidence.ev : MakotoPkg.Goals.G{goal} := by\n"
           f"  unfold MakotoPkg.Goals.G{goal}\n")
    for line in normalize_script(script).split("\n"):
        out += ("  " + line if line else "") + "\n"
    return out


def check_wrapper_template():
    blocks = re.findall(rb"```lean\n(.*?)```", APPENDIX, re.DOTALL)
    template, = [b for b in blocks if b.startswith(b"import Makoto.Proof.Auto")]
    if wrapper("<n>", "<script, each line indented by two spaces>").encode() != template:
        raise SystemExit("the harness wrapper differs from A1 §8.7")


def module_frame(stem):
    paragraph = APPENDIX.split(f"- `{stem}`: the prologue".encode(), 1)[1].split(b"\n- ", 1)[0]
    prologue, footer = re.match(rb"\s*`([^`]+)`.*?the footer `([^`]+)`", paragraph, re.DOTALL).groups()
    return prologue.replace(rb"\n", b"\n"), footer.replace(rb"\n", b"\n")


def lean(scratch, args, timeout=TIMEOUT):
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([str(scratch), env["LEAN_PATH"]])
    start = time.monotonic()
    try:
        result = subprocess.run(["lean", "-j1", *map(str, args)], env=env, cwd=scratch,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                                timeout=timeout)
        code, out = result.returncode, result.stdout
    except subprocess.TimeoutExpired as e:
        code, out = -1, f"timeout after {timeout}s\n{e.stdout or ''}"
    return code, out, time.monotonic() - start


# --------------------------------------------------------------------------------------
# Inputs


def read_goal_list(path):
    goals = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        m = re.match(r"G([1-9][0-9]*) (\S+) (\S+) (sha256:[0-9a-f]{64})", line)
        if m:
            goals[int(m.group(1))] = (m.group(2), m.group(4))
    return goals


def read_expected():
    expected, rejected = {}, set()
    for number, line in enumerate(EXPECTED.read_text(encoding="utf-8").splitlines(), 1):
        # Comment lines start with `#`; obligation ids contain `#` themselves.
        if not line.strip() or line.lstrip().startswith("#"):
            continue
        parts = line.split()
        if parts[1:] == ["Defs", "rejected"]:
            rejected.add(parts[0])
            continue
        # `<program> G<n> <status> <obligation id>`, optionally followed by a note.
        m = re.fullmatch(r"G([1-9][0-9]*)", parts[1]) if len(parts) >= 4 else None
        if not m or parts[2] not in ("auto", "script", "open"):
            raise SystemExit(f"{EXPECTED}:{number}: expected `<program> G<n> auto|script|open <id> [note]`")
        key = (parts[0], int(m.group(1)))
        if key in expected:
            raise SystemExit(f"{EXPECTED}:{number}: second expectation for {parts[0]} G{key[1]}")
        expected[key] = (parts[2], parts[3])
    return expected, rejected


def read_proofs(program):
    """Package-format proof files (A2 §7): `-- @goal <id> <digest>` headers."""
    scripts = {}
    base = PROOFS / program
    for path in sorted(base.rglob("*.proof")) if base.exists() else []:
        current = None
        for number, line in enumerate(path.read_text(encoding="utf-8").replace("\r\n", "\n").split("\n"), 1):
            if line.startswith("-- @goal"):
                m = re.fullmatch(r"-- @goal (\S+) (sha256:[0-9a-f]{64})", line)
                if not m:
                    raise SystemExit(f"{path}:{number}: malformed header")
                current = [m.group(1), m.group(2), []]
                if current[0] in scripts:
                    raise SystemExit(f"{path}:{number}: second script for {current[0]}")
                scripts[current[0]] = current
            elif current is not None:
                current[2].append(line)
            elif line.strip() and not line.startswith("--"):
                raise SystemExit(f"{path}:{number}: text before the first header")
    return {gid: (digest, normalize_script("\n".join(lines)), path)
            for gid, (_, digest, lines) in scripts.items()}


# --------------------------------------------------------------------------------------
# Elaboration


class Package:
    def __init__(self, golden, program, rejected):
        self.program = program
        self.golden = golden / program
        self.scratch = SCRATCH / program
        self.goals = read_goal_list(self.golden / "goals.txt")
        self.rejected = rejected
        self.problems = []
        self.notes = []
        self.ready = False

    def build(self):
        shutil.rmtree(self.scratch, ignore_errors=True)
        pkg = self.scratch / "MakotoPkg"
        pkg.mkdir(parents=True)
        defs = (self.golden / "Defs.lean").read_bytes()
        goals = (self.golden / "Goals.lean").read_bytes()
        (pkg / "Defs.lean").write_bytes(defs)
        code, out, _ = lean(self.scratch, [*FIXED, "--root", self.scratch, "-o", pkg / "Defs.olean", pkg / "Defs.lean"])
        admitted = code == 0 and not out.strip()
        if self.rejected:
            if admitted:
                self.problems.append("Defs: expected Lean to reject the definitions, but they were admitted")
                return
            if REJECTED_MARKER not in out:
                self.problems.append(f"Defs: rejected without the makoto_decreasing diagnostic\n{out}")
                return
            if b"MakotoPkg.m_" in goals:
                self.problems.append("Defs: rejected definitions, and the goals refer to them")
                return
            self.notes.append("Defs rejected by makoto_decreasing (expected); goals elaborated against the empty Defs module")
            (pkg / "Defs.lean").write_bytes(b"\n".join(module_frame("Defs")))
            code, out, _ = lean(self.scratch, [*FIXED, "--root", self.scratch, "-o", pkg / "Defs.olean", pkg / "Defs.lean"])
            admitted = code == 0 and not out.strip()
        if not admitted:
            self.problems.append(f"Defs did not elaborate cleanly\n{out}")
            return
        (pkg / "Goals.lean").write_bytes(goals)
        code, out, _ = lean(self.scratch, [*FIXED, "--root", self.scratch, "-o", pkg / "Goals.olean", pkg / "Goals.lean"])
        if code or out.strip():
            self.problems.append(f"Goals did not elaborate cleanly\n{out}")
            return
        self.ready = True

    def audit(self, module):
        source = self.scratch / f"Audit_{module}.lean"
        source.write_text(AUDIT.replace("TEST_MODULE", module).replace("BASE_MODULE", "MakotoPkg.Goals"),
                          encoding="utf-8")
        code, out, _ = lean(self.scratch, ["-DwarningAsError=true", source])
        return code == 0 and "error" not in out, out

    def attempt(self, n, script, tag, audit):
        """Elaborate the wrapper; returns (closed | open | error, seconds, output)."""
        module = f"{tag}_G{n}"
        source = self.scratch / f"{module}.lean"
        source.write_text(wrapper(n, script), encoding="utf-8")
        code, out, seconds = lean(self.scratch, ["--root", self.scratch, "-o", source.with_suffix(".olean"), source])
        if code == 0 and not out.strip():
            if audit:
                ok, report = self.audit(module)
                if not ok:
                    return "error", seconds, f"audit failed\n{report}"
            return "closed", seconds, out
        if code != 0 and any(marker in out for marker in OPEN_MARKERS):
            return "open", seconds, out
        return "error", seconds, out

    def refute(self, numbers, audit):
        """Compile `refute/<program>.lean`; it must prove `¬ G<n>` for each open goal."""
        path = REFUTE / f"{self.program}.lean"
        if not numbers:
            if path.exists():
                return [f"{path.name}: no goal is expected to stay open"]
            return []
        if not path.exists():
            return [f"missing {path.relative_to(ROOT)} for open goals {sorted(numbers)}"]
        text = path.read_text(encoding="utf-8")
        found = {int(n) for n in re.findall(r"^theorem refute_G([1-9][0-9]*) : ¬ MakotoPkg\.Goals\.G\1 :=", text, re.M)}
        problems = []
        if found != set(numbers):
            problems.append(f"{path.name}: refutes {sorted(found)}, expected exactly {sorted(numbers)}")
        module = "Refute"
        source = self.scratch / f"{module}.lean"
        shutil.copyfile(path, source)
        code, out, _ = lean(self.scratch, ["--root", self.scratch, "-o", source.with_suffix(".olean"), source])
        if code or out.strip():
            problems.append(f"{path.name} did not elaborate cleanly\n{out}")
        elif audit:
            ok, report = self.audit(module)
            if not ok:
                problems.append(f"{path.name}: audit failed\n{report}")
        return problems


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--golden", type=Path, default=DEFAULT_GOLDEN)
    parser.add_argument("--program", action="append", default=[])
    parser.add_argument("--goal", type=int, action="append", default=[])
    parser.add_argument("--jobs", type=int, default=max(1, min(12, (os.cpu_count() or 2) - 2)))
    parser.add_argument("--no-audit", action="store_true")
    parser.add_argument("--record", type=Path, help="write the observed outcome per goal to this file")
    args = parser.parse_args()

    if "LEAN_PATH" not in os.environ:
        os.chdir(ROOT)
        os.execvp("lake", ["lake", "env", "python3", str(Path(__file__).resolve()), *sys.argv[1:]])
    golden = args.golden.resolve()
    if not golden.is_dir():
        print(f"Real-goal harness skipped: no golden directory at {golden}")
        return 0
    check_wrapper_template()
    expected, rejected = read_expected()
    programs = sorted(p.name for p in golden.iterdir() if (p / "goals.txt").exists())
    known = {program for program, _ in expected} | rejected
    failures = [f"golden program without expectations: {p}" for p in programs if p not in known]
    failures += [f"expectations for a missing golden program: {p}" for p in sorted(known - set(programs))]
    for program, n in sorted(expected):
        if program in programs and n not in read_goal_list(golden / program / "goals.txt"):
            failures.append(f"{program} G{n}: expected, but goals.txt has no such goal")
    if args.program:
        programs = [p for p in programs if p in args.program]
    if args.goal and len(programs) != 1:
        raise SystemExit("--goal needs exactly one --program")
    audit = not args.no_audit

    packages = [Package(golden, p, p in rejected) for p in programs]
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        list(pool.map(Package.build, packages))

        jobs = []
        for pkg in packages:
            scripts = read_proofs(pkg.program)
            for gid in scripts:
                if gid not in {i for i, _ in pkg.goals.values()}:
                    failures.append(f"{pkg.program}: script for an unknown obligation {gid}")
            for n, (gid, digest) in sorted(pkg.goals.items()):
                if (pkg.program, n) not in expected:
                    failures.append(f"{pkg.program} G{n} ({gid}): no expectation")
                    continue
                want, want_id = expected[(pkg.program, n)]
                if want_id != gid:
                    failures.append(f"{pkg.program} G{n}: expectation names {want_id}, goals.txt has {gid}")
                if args.goal and n not in args.goal:
                    continue
                if not pkg.ready:
                    continue
                script = scripts.get(gid)
                if script and script[0] != digest:
                    failures.append(f"{pkg.program} G{n} ({gid}): stale script, recorded {script[0]}, goal {digest}")
                jobs.append((pkg, n, gid, want, script,
                             pool.submit(pkg.attempt, n, "ukehi_auto", "Auto", audit),
                             pool.submit(pkg.attempt, n, script[1], "Script", audit) if script else None))
        refutations = {}
        for pkg in packages:
            if pkg.ready and not args.goal:
                numbers = [n for (p, n), (want, _) in expected.items() if p == pkg.program and want == "open"]
                refutations[pkg.program] = pool.submit(pkg.refute, numbers, audit)

        lines, record = [], []
        current = None
        for pkg, n, gid, want, script, auto_job, script_job in jobs:
            if pkg is not current:
                current = pkg
                lines.append(f"== {pkg.program}")
                lines += [f"   {note}" for note in pkg.notes]
            outcome, seconds, out = auto_job.result()
            record.append(f"{pkg.program} G{n} {outcome} {gid}")
            verdict = f"ukehi_auto {outcome} ({seconds:.1f}s)"
            ok = True
            if outcome == "error":
                ok = False
                failures.append(f"{pkg.program} G{n} ({gid}): ukehi_auto wrapper failed unexpectedly\n{out}")
            elif want == "auto" and outcome != "closed":
                ok = False
                failures.append(f"{pkg.program} G{n} ({gid}): expected ukehi_auto to close it\n{out}")
            elif want in ("script", "open") and outcome == "closed":
                ok = False
                failures.append(f"{pkg.program} G{n} ({gid}): ukehi_auto closed a goal expected `{want}`"
                                + (" (refuted goal: unsound!)" if want == "open" else "; update expected.txt"))
            if script_job:
                s_outcome, s_seconds, s_out = script_job.result()
                verdict += f", script {s_outcome} ({s_seconds:.1f}s)"
                if want == "open":
                    ok = False
                    failures.append(f"{pkg.program} G{n} ({gid}): a script exists for a goal expected to stay open")
                elif s_outcome != "closed":
                    ok = False
                    failures.append(f"{pkg.program} G{n} ({gid}): stored script failed\n{s_out}")
            elif want == "script":
                ok = False
                failures.append(f"{pkg.program} G{n} ({gid}): expected a stored script in {PROOFS.relative_to(ROOT)}/{pkg.program}")
            lines.append(f"{'  ' if ok else '! '} G{n:<3} {want:<6} {verdict}  {gid}")
        for pkg in packages:
            failures += [f"{pkg.program}: {p}" for p in pkg.problems]
            if pkg.program in refutations:
                failures += [f"{pkg.program}: {p}" for p in refutations[pkg.program].result()]

    print("\n".join(lines), flush=True)
    if args.record:
        args.record.write_text("\n".join(record) + "\n", encoding="utf-8")
    counts = {}
    for (program, n), (want, _) in expected.items():
        if program in programs and (not args.goal or n in args.goal):
            counts[want] = counts.get(want, 0) + 1
    summary = ", ".join(f"{counts.get(k, 0)} {k}" for k in ("auto", "script", "open"))
    if failures:
        print("\n".join(["", "Real-goal harness FAILED:", *failures]), file=sys.stderr)
        return 1
    print(f"Real-goal harness passed: {len(jobs)} goals in {len(packages)} programs ({summary})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
