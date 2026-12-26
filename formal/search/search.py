#!/usr/bin/env python3
"""Look for programs that the native checker proves and that then go wrong.

Each seed names one source program. The compiler must prove every obligation of the program
before the reference interpreter runs it. The interpreter checks every bound, variant,
arithmetic operation, assertion, contract and invariant again. A fault after acceptance is
a soundness defect of the compiler. A refusal is never a defect, except `E0890`, by which
the front end reports a defect of its own.

    python3.12 -B formal/search/search.py --compiler PATH --family data --seeds 0 10000

With `--driver MAKOTOC` each program that ran is also compiled three times: with runtime
checks, as a release, and as a release with the address and undefined behavior sanitizers.
All of them must print what the interpreter printed.

The result depends on the seeds and the time limit only. A run that finds nothing is an
observation about these programs. It does not prove anything about others.
"""
import argparse, collections, concurrent.futures as cf, hashlib, json, os, re, subprocess, sys, tempfile, threading
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import arithmetic_claims, collection_claims, compiled_values, contract_claims, data_programs  # noqa: E402

FILES = ("search.py", "data_programs.py", "arithmetic_claims.py", "contract_claims.py", "collection_claims.py", "compiled_values.py")
# Taken at the start, so that a later edit cannot change what a report names.
SOURCES = {f: hashlib.sha256((Path(__file__).resolve().parent / f).read_bytes()).hexdigest() for f in FILES}
# The language flags of the native recipe in crates/makoto-cgen/src/recipe.rs.
CC = ["/usr/bin/clang", "-std=c11", "-fwrapv", "-fno-strict-aliasing", "-w", "-fno-stack-protector", "-fno-builtin", "-D_FORTIFY_SOURCE=0"]
BUILDS = {"checked": ([], ["-O3"]), "release": (["--release"], ["-O3"]),
          "sanitized": (["--release"], ["-O1", "-g", "-fno-wrapv", "-fsanitize=address,undefined", "-fno-sanitize-recover=all"])}

MANIFEST = '''[package]
name = "search"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"

[capabilities]
io = true
alloc = true
'''
COUNT = 16
# Text that a rewrite of the back end leaves in the C file.
REWRITES = {"grouped sum": "partial_sum", "grouped count": "matches +=", "whole-slice order": "memcmp(a, b,", "grouped comparison": "uint64_t different = 0;", "grouped search": "0x0101010101010101",
            "shared table": "mk_table", "leading zeros": "__builtin_clz", "powers table": "powers[]", "checked sum": "sum ^ v"}


class Runner:
    def __init__(self, compiler, work, limit, driver=None):
        self.compiler, self.work, self.limit, self.driver = compiler, work, limit, driver
        self.rewrites, self.tried, self.lock = collections.Counter(), {}, threading.Lock()
        self.env = {"PATH": "/usr/bin:/bin", "HOME": str(work), "KAMOTSU_EVIDENCE_CACHE": "off", "KAMOTSU_JOBS": "1"}

    def package(self, name, text):
        root = self.work / name
        (root / "src").mkdir(parents=True, exist_ok=True)
        (root / "Kamotsu.toml").write_text(MANIFEST)
        (root / "src/main.mkt").write_text(text)
        return root

    def call(self, root, *args):
        return subprocess.run([self.compiler, "--package", str(root), *args], env=self.env, capture_output=True, text=True, timeout=self.limit)

    def run(self, root):
        """(kind, message): `fault` only for a program the compiler accepted and started."""
        r = self.call(root, "run")
        errors = re.findall(r"^error\[(\w+)\]: (.*)", r.stderr, re.M)
        started = "Interpreter  running" in r.stderr
        if r.returncode == 0 and started:
            return self.native(root, r.stdout) if self.driver else ("ran", "")
        codes = ",".join(sorted({c for c, _ in errors})) or f"exit {r.returncode}"
        text = errors[0][1] if errors else r.stderr[-300:]
        return ("fault " if started else "internal " if "E0890" in codes else "refused ") + codes, text

    def native(self, root, expected):
        """Compile the program and compare its output with the interpreter's."""
        text = {}
        for name, (mode, flags) in BUILDS.items():
            key = tuple(mode)
            if key not in text:
                r = subprocess.run([self.driver, "emit-c", *mode, str(root)], env=self.env, capture_output=True, text=True, timeout=self.limit)
                if r.returncode:
                    return "refused emit-c", r.stderr[-300:]
                text[key] = r.stdout
            (root / f"{name}.c").write_text(text[key])
            if name != "sanitized":
                with self.lock:
                    self.rewrites.update(f"{k}, {name}" for k, mark in REWRITES.items() if mark in text[key].split("int main(")[0])
            r = subprocess.run([*CC, *flags, "-o", str(root / name), str(root / f"{name}.c")], env=self.env, capture_output=True, text=True, timeout=self.limit)
            if r.returncode:
                return "fault cc " + name, r.stderr[:300]
            r = subprocess.run([str(root / name)], env=self.env, capture_output=True, text=True, timeout=self.limit)
            if r.returncode or r.stdout != expected:
                lines = [f"{x} instead of {y}" for x, y in zip(r.stdout.splitlines(), expected.splitlines()) if x != y]
                error = re.search(r"(runtime error|ERROR: \w+Sanitizer).*", r.stderr)
                return "fault " + name, f"exit {r.returncode}: " + (error[0] if error else "; ".join(lines[:3]) or r.stderr[-200:])
        return "ran", ""

    def data(self, seed):
        return (*self.run(self.package(f"data-{seed}", data_programs.Gen(seed).program())), 0)

    def arithmetic(self, seed):
        return self.claims("arithmetic", arithmetic_claims, seed)

    def contracts(self, seed):
        return self.claims("contracts", contract_claims, seed)

    def collections(self, seed):
        """Prove the claims, replace each open one by `true`, and repeat until the program runs."""
        name, module, drop = f"collections-{seed}", collection_claims, set()
        self.tried[seed] = module.claims(module.program(seed))
        for _ in range(8):
            found, *refused = self.coverage(self.package(name, module.program(seed, drop)))
            if found is None:
                return (*refused, 0)
            new = module.blame(found) - drop
            drop |= new
            text = module.program(seed, drop)
            kind, message = self.run(self.package(name, text))
            if not kind.startswith("refused K02") or not new:
                return kind, message, module.claims(text)
        return "refused rounds", str(sorted(new)), 0

    def compiled(self, seed):
        return self.claims("compiled", compiled_values, seed, 8)

    def coverage(self, root):
        """All obligations with their state, or None and the reason of a refusal."""
        r = self.call(root, "--message-format", "json", "proof-coverage")
        for line in r.stdout.splitlines():
            x = json.loads(line)
            if x.get("kind") == "proof-coverage":
                return x["obligations"], "", ""
        codes = sorted(set(re.findall(r'"code":"(\w+)"', r.stdout + r.stderr)))
        text = "; ".join(re.findall(r'"message":"(.*?)","notes"', r.stdout + r.stderr)[:2])
        return None, ("internal " if "E0890" in codes else "refused ") + ",".join(codes), text

    def claims(self, family, module, seed, count=COUNT):
        """Prove some functions, drop those with an open obligation, and run the others."""
        root = self.package(f"{family}-{seed}", module.program(seed, count=count))
        found, *refused = self.coverage(root)
        if found is None:
            return (*refused, 0)
        names = {f"f{i}" for i in range(count)}
        open_ = {o["id"].split("::")[1].split("#")[0].removeprefix("all_").removeprefix("run_").split("_")[0] for o in found if not o["replayed"]}
        if open_ - names:
            return "refused driver", str(sorted(open_ - names)), 0
        self.package(root.name, module.program(seed, names - open_, count=count))
        claims = len(names - open_) if family == "compiled" else sum(o["class"] == "assert" and o["replayed"] for o in found)
        return (*self.run(root), claims)


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--compiler", type=Path, required=True)
    p.add_argument("--family", choices=("data", "arithmetic", "contracts", "collections", "compiled"), required=True)
    p.add_argument("--driver", type=Path, help="makotoc of the same build: also compile each program and compare the output")
    p.add_argument("--seeds", type=int, nargs=2, metavar=("FIRST", "END"), required=True)
    p.add_argument("--jobs", type=int, default=os.cpu_count())
    p.add_argument("--limit", type=int, default=60, help="seconds for each compiler call")
    p.add_argument("--work", type=Path, help="keep the generated packages here")
    p.add_argument("--report", type=Path)
    p.add_argument("--expect-fault", action="store_true", help="control: succeed only if some accepted program faults")
    a = p.parse_args()
    hold = None if a.work else tempfile.TemporaryDirectory(prefix="makoto-search-")
    work = (a.work or Path(hold.name)).resolve()
    work.mkdir(parents=True, exist_ok=True)
    compiler = a.compiler.resolve()
    if a.family == "compiled" and not a.driver:
        p.error("the compiled family needs --driver")
    runner = Runner(str(compiler), work, a.limit, str(a.driver.resolve()) if a.driver else None)

    def one(seed):
        try:
            return seed, *getattr(runner, a.family)(seed)
        except subprocess.TimeoutExpired:
            return seed, "timeout", "", 0

    built = [hashlib.sha256(x.read_bytes()).hexdigest() if x else None for x in (compiler, a.driver)]
    tried = []
    counts, claims, bad, notes = collections.Counter(), 0, [], {}
    with cf.ThreadPoolExecutor(a.jobs) as pool:
        for seed, kind, text, proved in pool.map(one, range(*a.seeds)):
            counts[kind] += 1
            claims += proved if kind == "ran" else 0
            tried += [runner.tried[seed]] if kind == "ran" and seed in runner.tried else []
            notes.setdefault(kind, (seed, text[:240]))
            if kind.startswith(("fault", "internal")):
                bad.append({"seed": seed, "kind": kind, "message": text})
                print(f"{kind}: seed {seed}: {text[:300]}", flush=True)
    report = {
        "schema": "makoto.search.v0", "family": a.family, "seeds": a.seeds, "limit": a.limit,
        "compiler": built[0], "driver": built[1],
        "sources": SOURCES,
        "rewrites": dict(sorted(runner.rewrites.items())), "claims_attempted": sum(tried) if tried else None,
        "counts": dict(sorted(counts.items())), ("compared_functions" if a.family == "compiled" else "proved_claims_run"): claims, "findings": bad,
    }
    text = json.dumps(report, indent=1, sort_keys=True) + "\n"
    if a.report:
        a.report.write_text(text)
    print(f"{a.family}: {counts['ran']} of {sum(counts.values())} programs were proved and ran" + (f", with {claims} " + ("compared functions" if a.family == "compiled" else "proved claims") if claims else ""))
    for kind, n in counts.most_common():
        if kind != "ran":
            print(f"  {n} {kind}, first seed {notes[kind][0]}: {notes[kind][1]}")
    faults = any(b["kind"].startswith("fault") for b in bad)
    if a.expect_fault:
        print("control: a fault was found" if faults else "control: NO fault was found")
        return 0 if faults else 1
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
