"""Qualify the 29 allocation outcomes of a verified Darwin ARM64 kvstore demo.

The interpreter replays the actual linked instructions, including stubs,
under a concrete ABI with modeled libSystem calls. This finite check trusts
Xcode's LLVM listing, dyld_info and the Python model. It does not imply
correctness on arbitrary inputs, heaps, operating systems or binaries.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

import drop_sites
import drops
import reads
import sites
from linked import StoreImage, require
from machine import Machine
from controls import mutations

# The two writes, first read, deletion, missing read, undo, restored read.
SIZES = [6, 6, 1, 2, 4, 72, 48,
         6, 6, 1, 2, 4, 8, 3, 72,
         6, 5, 6, 6, 72, 6, 6, 1, 2, 4, 8, 6, 5]
KEY_READS = (16, 21, 27)
VALUE_READS = (17, 28)


def tagged(kind, data):
    return "sha256:" + hashlib.sha256(b"makoto." + kind.encode() + b".v1\0" + data).hexdigest()


def strict_json(data):
    def unique(pairs):
        require(len(dict(pairs)) == len(pairs), "duplicate JSON key")
        return dict(pairs)

    return json.loads(data.decode("utf-8"), object_pairs_hook=unique)


def canonical(value):
    return json.dumps(value, sort_keys=True, allow_nan=False, separators=(",", ":")).encode()


def expected(n):
    if n is None:
        output = b"green\n-\ngreen\n"
    else:
        output = b"green\n-\n" if n >= 22 else b"green\n" if n >= 18 else b""
        if n in KEY_READS + VALUE_READS:
            output += b"out of memory\n"
    return dict(fail_at=n, allocations=n or 28, stdout=list(output), stderr=[], status=int(n is not None))


def traces(data, core, generated_c):
    series = strict_json(data)
    # Canonical byte comparison distinguishes booleans, floats and integers.
    reference = [expected(None), *map(expected, range(1, 29))]
    require(canonical(series) == canonical(dict(core=core, generated_c=generated_c, runs=reference)),
            "Core trace mismatch")
    return series["runs"]


def verify(args):
    package = args.package.resolve(strict=True)
    ofuda = args.ofuda.resolve(strict=True)
    executable = ofuda.with_suffix("")
    data, artifact = ofuda.read_bytes(), executable.read_bytes()
    release = strict_json(data)
    require(release["package"]["name"] == "kvstore" and release["package"]["kind"] == "bin"
            and release["codegen"]["recipe"]["id"] == "cc-macos-arm64/1"
            and release["toolchain"]["saniwa_profile"] == "makoto-linear/4"
            and not release["assumptions"] and not release["partial"]
            and release["summary"] == dict(total=2031, proved=2031, open=0, assumed=0),
            "unexpected release or incomplete source proof")
    # Replay with the matching verifier and compare its identities to the
    # exact bytes retained for simulation. No file supplied as a trace can
    # stand in for the verified executable.
    cmd = [args.kamotsu.resolve(strict=True), "--message-format", "json", "--package", package, "verify",
           "--unreviewed", "--policy", package / "Kotowari.toml", ofuda, executable]
    env = dict(os.environ, PATH="/usr/bin:/bin:/usr/sbin:/sbin", KAMOTSU_EVIDENCE_CACHE="off")
    log = subprocess.check_output(cmd, env=env, stderr=subprocess.STDOUT)
    result, = [r for r in map(strict_json, log.splitlines()) if r["kind"] == "verify"]
    require(result["outcome"] == "accepted" and result["artifact"] == tagged("artifact", artifact)
            and result["ofuda"] == tagged("ofuda", data), "release identity mismatch")
    return release, result, artifact


def replay(image, series):
    seen, runs = set(), []
    for trace in series:
        machine = Machine(image, trace["fail_at"])
        observed = machine.run()
        require(observed == trace, f"linked execution differs from Core for failure {trace['fail_at']}")
        require(machine.flushes == machine.output.count(b"\n"), "line flush count changed")
        if trace["fail_at"] is None:
            calls = machine.calls
            require([size for _, size in calls] == SIZES, "allocation sizes changed")
            for indices, function in ((KEY_READS, "_mk_fn6"), (VALUE_READS, "_mk_fn23")):
                sites = {calls[i - 1][0] for i in indices}
                require(len(sites) == 1 and image.function(next(iter(sites))) == function,
                        f"wrong allocation site in {function}")
        require(machine.calls == calls[:trace["allocations"]], "allocation prefix changed")
        seen.update(machine.visited)
        runs.append(dict(observed, steps=machine.steps, flushes=machine.flushes,
                         reads=reads.check(machine, trace), drops=drops.check(machine, trace)))
    sections = {}
    for part in (image.text, image.stubs):
        n = len(seen.intersection(range(part.addr, part.addr + part.size, 4)))
        sections[part.name] = dict(visited=n, total=part.size // 4)
    return dict(instructions=sections, runs=runs,
                allocations=[dict(pc=hex(pc), symbol=image.function(pc), size=n) for pc, n in calls])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("package", "kamotsu", "ofuda", "traces"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--report", type=Path, help="write a new JSON file only on success")
    parser.add_argument("--mutations", action="store_true")
    parser.add_argument("--lean", action="store_true",
                        help="check linked read sites and both history destructors in Lean")
    parser.add_argument("--export-proofs", type=Path, metavar="DIR",
                        help="retain the checked Lean sources in a new directory")
    args = parser.parse_args()
    if args.export_proofs is not None and (not args.lean or args.export_proofs.exists()):
        parser.error("--export-proofs requires --lean and a new directory")
    if args.report is not None and args.report.exists():
        parser.error("--report requires a new file")
    release, result, artifact = verify(args)
    raw = args.traces.read_bytes()
    generated_c = release["codegen"]["generated_c"]
    series = traces(raw, release["core"], generated_c)
    with tempfile.TemporaryDirectory(prefix="kvstore-arm64-") as tmp:
        path = Path(tmp) / "kvstore"
        path.write_bytes(artifact)
        image = StoreImage(path)
        report = replay(image, series)
        if args.lean:
            report["lean_read_sites"] = sites.check(image, Path(tmp))
            report["lean_drops"] = drop_sites.check(image, Path(tmp), report["runs"])
        controls = mutations(path, image, traces, release["core"], generated_c, series) if args.mutations else []
        if args.mutations:
            controls.extend(drops.controls(image, series))
        if args.export_proofs is not None:
            args.export_proofs.mkdir()
            for file in Path(tmp).rglob("*.lean"):
                dest = args.export_proofs / file.relative_to(tmp)
                dest.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(file, dest)
    report.update(verification=result, core=release["core"], generated_c=generated_c,
                  source_tree=release["sources"]["tree"],
                  trace_sha256=hashlib.sha256(raw).hexdigest(), controls=controls,
                  scope="Concrete ARM64 execution with modeled libSystem calls")
    if args.report:
        with args.report.open("xb") as stream:
            stream.write(canonical(report) + b"\n")
    count = sum(len(r["reads"]) for r in report["runs"])
    print(f"Verified {result['ofuda']} and simulated all 29 Core traces, including {count} reads. "
          f"Instruction coverage {report['instructions']}. Checked {len(controls)} controls.")
    helpers = [row for run in report["runs"] for row in run["drops"]]
    print(f"Checked {len(helpers)} history destructor calls, {sum(len(r['frees']) for r in helpers)} "
          f"releases inside them, {sum(r['caller_free'] is not None for r in helpers)} by callers "
          f"and {sum('detach' in r for r in helpers)} successful undo paths.")
    if args.lean:
        print("Lean and leanchecker checked both outcomes at all three linked read sites, "
              "undo detachment and both history destructors with their shared free stub.")


if __name__ == "__main__":
    main()
