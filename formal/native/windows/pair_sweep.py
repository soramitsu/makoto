"""Exercise the compiled Lean model on every input of length zero, one or two."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

import pe
import receipt
import refine


COUNT = 1 + 256 + 256 * 256


def compile_sweep(directory, arch, binary):
    # Compile only local sources and the literal PE bytes. Never import code
    # from a downloaded proof bundle or execute the Windows binary here.
    refine.prepare_toolchain(directory)
    modules = (*refine.MODEL, "PairSweep")
    for module in modules:
        shutil.copyfile(refine.HERE / f"{module}.lean", directory / f"{module}.lean")
    main = "import PE\nimport PairSweep\n" + refine.PRELUDE + refine.program(arch, binary) + """
def main (args : List String) : IO Unit := do
  let [start, stop] := args | throw (IO.userError "expected two input indices")
  checkPair program start.toNat! stop.toNat!
"""
    (directory / "Main.lean").write_text(main, encoding="utf-8")
    env = dict(os.environ, LEAN_PATH=str(directory))
    sources = []
    for name in (*modules, "Main"):
        sources.append(f"{name}.c")
        subprocess.run(["lean", "-c", f"{name}.c", "-o", f"{name}.olean", f"{name}.lean"],
                       cwd=directory, env=env, check=True)
    tool = directory / "sweep"
    subprocess.run(["leanc", "-O2", *sources, "-o", tool], cwd=directory, env=env, check=True)
    return tool


def ranges(jobs):
    chunk = (COUNT + jobs - 1) // jobs
    for start in range(0, COUNT, chunk):
        yield start, min(start + chunk, COUNT)


def compare_statuses(reference, actual):
    if len(reference) != COUNT or len(actual) != COUNT:
        raise ValueError("incomplete pair sweep")
    for i, (expected, result) in enumerate(zip(reference, actual, strict=True)):
        if expected != result:
            if i < 65536:
                data = i.to_bytes(2, "big")
            else:
                data = bytes([i % 256]) if i < 65792 else b""
            raise ValueError(f"pair input {data.hex() or 'EOF'}: Core {expected}, PE {result}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("arch", choices=pe.MACHINES)
    parser.add_argument("binary", type=Path, help="pair.exe from the Windows gate")
    parser.add_argument("--report", type=Path, help="require the artifact digest in this refinement report")
    parser.add_argument("--core-runner", type=Path, help="local windows_pair_audit built by Cargo")
    parser.add_argument("--statuses", type=Path, help="new file for exit statuses agreed by both evaluators")
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    if args.core_runner and not args.report:
        parser.error("--core-runner requires --report")
    if args.statuses and not args.core_runner:
        parser.error("--statuses requires --core-runner")
    binary = args.binary.read_bytes()
    pe.parse(binary, args.arch)
    artifact = receipt.digest("artifact", binary)
    reference = None
    if args.report is not None:
        report = json.loads(args.report.read_bytes())
        if report["architecture"] != args.arch or report["entries"]["pair"]["artifact"] != artifact:
            raise ValueError("pair executable differs from the refinement report")
        refine.check_model(report)
        if args.core_runner:
            core = report["entries"]["pair"]["core"]
            reference = subprocess.check_output([args.core_runner.resolve(), core],
                                                env=dict(os.environ, PATH="", KAMOTSU_EVIDENCE_CACHE="off"))
    with tempfile.TemporaryDirectory(prefix="windows-pair-") as tmp:
        tool = compile_sweep(Path(tmp), args.arch, binary)

        def run(bounds):
            data = subprocess.check_output([tool, *map(str, bounds)])
            if len(data) != bounds[1] - bounds[0]:
                raise ValueError(f"wrong number of exit statuses for {bounds}")
            return data

        with ThreadPoolExecutor(max_workers=args.jobs) as workers:
            statuses = b"".join(workers.map(run, ranges(args.jobs)))
    if reference is not None:
        compare_statuses(reference, statuses)
        if args.statuses:
            with args.statuses.open("xb") as output:
                output.write(statuses)
        print(f"{args.arch} pair Core and PE statuses agree, SHA-256 {hashlib.sha256(statuses).hexdigest()}")
    print(f"{args.arch} pair {artifact} passed {COUNT} compiled-model cases")


if __name__ == "__main__":
    main()
