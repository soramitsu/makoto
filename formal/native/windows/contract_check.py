"""Replay the public function proofs directly from the released Windows Core."""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

import approval
import core_link
import provenance
import receipt
import refine


def check_inputs(args):
    refine.check_producer(args, args.inputs, args.arch)
    entries = {}
    builds = set()
    for name, count in refine.FIXTURES.items():
        image = (args.inputs / f"{name}.exe").read_bytes()
        raw = (args.inputs / f"{name}.ofuda").read_bytes()
        verdict = approval.parse((args.inputs / f"{name}.json").read_bytes())
        core, build = receipt.bind(name, count, args.arch, image, raw, verdict)
        entries[name] = dict(core=core)
        builds.add(build)
    if len(builds) != 1:
        raise ValueError("mixed Windows toolchains")
    return entries


def reject(directory, label, code, expected):
    # Require the kernel to reject this particular equality. A bad import,
    # timeout, parser error or an ineffective mutation is a failed control.
    result = subprocess.run(["lean", "-s", "131072", "-j", "2", "--stdin"], input=code,
                            cwd=directory, env=dict(os.environ, LEAN_PATH=str(directory)),
                            capture_output=True, encoding="utf-8", timeout=300)
    if (result.returncode != 1 or result.stderr or result.stdout.count("error:") != 1
            or "error: (kernel) declaration type mismatch" not in result.stdout
            or expected not in result.stdout):
        raise ValueError(f"failed {label} control: {result.stdout[:800]} {result.stderr[:300]}")
    print(f"rejected {label}", flush=True)


def controls(directory, proofs, entries, *, writers):
    # Exercise the very equalities used by Sealed.check, independently of
    # the receipt digest. Keep the implementation unchanged in every case.
    header = """import Interfaces
open Windows.Sealed NativeProof.CoreJson
set_option maxRecDepth 50000
set_option maxHeartbeats 100000000
"""

    def changed(name, edit, label):
        program = json.loads(core_link.read_core(proofs, entries, name))
        edit(program)
        code = header + f"""private def tree : J := {core_link.tree(program)}
example : projectCore ((interfaces .{name}).map Interface.path) tree =
    some (describe (interfaces .{name})) := by core_refl
"""
        reject(directory, label, code, "projectCore")

    if writers:
        def change_model(j):
            j["spec_fns"][0]["body"]["kind"]["Machine"][0] = "BitOr"

        changed("mask", change_model, "changed mask model operator")
        changed("transfer", lambda j: j["fns"][9]["ensures"].pop(), "missing transfer postcondition")
    else:
        files = receipt.specifications("octet")
        files["src/main.spec.mkt"] = files["src/main.spec.mkt"].replace(b"result == 77", b"result == 78")
        code = header + f"""private def files : Files := {core_link.spec_literal(files)}
example : read files = spell (interfaces .octet) := by core_refl
"""
        reject(directory, "changed octet specification text", code, "read files")

        def change_result(j):
            implication = j["fns"][5]["ensures"][1]["prop"]["kind"]["Binary"]
            implication[2]["kind"]["Binary"][2]["kind"]["Int"] = "78"

        changed("octet", change_result, "changed octet typed result")
        changed("pair", lambda j: j["fns"][5]["requires"].clear(), "missing pair preconditions")


def replay(directory, proofs, entries, *, mutations=False):
    refine.prepare_toolchain(directory)
    # Never run Lean code or load object files supplied by the archive.
    generated = {"CorePrograms": core_link.programs(proofs, entries),
                 "WriterPrograms": core_link.programs(proofs, entries, writers=True)}
    checked = {"Lean", "Std"}

    def prepare(module):
        if module in checked:
            return
        code = generated.get(module) or refine.module_path(module).read_text(encoding="utf-8")
        for dependency in re.findall(r"^import (\w+)$", code, re.MULTILINE):
            prepare(dependency)
        if refine.compile_module(directory, module, code):
            raise ValueError(f"unexpected proof output from {module}")
        checked.add(module)

    for writers in (False, True):
        prepare("WriterCorrect" if writers else "SourceCorrect")
        for name in core_link.theorems(writers):
            raw = core_link.read_core(proofs, entries, name)
            proof = core_link.contract_proof(name, raw)
            log = refine.compile_module(directory, name.capitalize() + "Public", proof)
            if log != [refine.axioms(name + "_contract_checked")]:
                raise ValueError(f"unexpected contract proof dependencies for {name}")
            print(f"{name} public contracts checked", flush=True)
        if mutations:
            controls(directory, proofs, entries, writers=writers)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("arch", choices=("x86_64", "aarch64"))
    parser.add_argument("--inputs", type=Path, required=True)
    parser.add_argument("--proofs", type=Path, required=True, help="refinement archive containing core/")
    parser.add_argument("--mutations", action="store_true", help="also check rejection of changed contracts")
    provenance.add_arguments(parser)
    args = parser.parse_args()
    provenance.check_arguments(parser, args)
    entries = check_inputs(args)
    with tempfile.TemporaryDirectory(prefix="windows-contracts-") as tmp:
        replay(Path(tmp), args.proofs, entries, mutations=args.mutations)


if __name__ == "__main__":
    main()
