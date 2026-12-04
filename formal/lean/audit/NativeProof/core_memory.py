"""Directly reify the borrowed production interpreter's typed executable Core."""

import json
from pathlib import Path
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
KERNEL = ROOT / "crates/kamotsu/src/native_proof"
LIBS = ("makoto_core", "makoto_front", "makoto_interp")


def observer(where):
    # Cargo supplies the actual locked dependency units for the production
    # frontend, Core and interpreter. Cargo's metadata JSON contains only
    # paths to libraries; no Program or executable instruction crosses it.
    manifest = subprocess.check_output(
        ["cargo", "build", "--locked", "--offline", "-p", "kamotsu", "--lib",
         "--message-format=json-render-diagnostics"], cwd=ROOT, text=True,
    )
    libraries = {}
    for line in manifest.splitlines():
        rec = json.loads(line)
        if rec["reason"] == "compiler-artifact" and rec["target"]["name"] in LIBS:
            paths = [Path(n) for n in rec["filenames"] if n.endswith(".rlib")]
            if len(paths) == 1:
                libraries[rec["target"]["name"]] = paths[0]
    source = (KERNEL / "kernel.rs").read_bytes()
    accessor = b"""
pub(super) fn borrow_live() -> Result<(&'static Program, FnId), String> {
    let installed = kernel()?;
    Ok((installed.interpreter.program(), installed.contradiction))
}
"""
    (where / "kernel.rs").write_bytes(source + accessor)
    shutil.copyfile(KERNEL / "kernel.mkt", where / "kernel.mkt")
    shutil.copyfile(HERE / "core_memory.rs", where / "observer.rs")
    binary = where / "memory-observer"
    cmd = ["rustc", "--edition=2021", "-Adead_code", where / "observer.rs",
           "-L", "dependency=" + str(libraries["makoto_core"].parent)]
    for name in LIBS:
        cmd += ["--extern", name + "=" + str(libraries[name])]
    subprocess.run([*cmd, "-o", binary], check=True)
    return binary


def check(where, ids, lean, checker, env):
    binary = observer(where)
    module = ["import DecodedCore", "import audit.NativeProof.CoreMemory",
              "open NativeProof TypeErasure", "set_option maxRecDepth 8192",
              "set_option maxHeartbeats 4000000", "namespace LiveKernel"]
    text = subprocess.check_output([binary, "original"], text=True)
    entry = ids["contradiction"]
    module += [text,
        f"theorem entry : observedEntry = {entry} := rfl",
        "theorem inMemory : observedProgram = actualTyped := rfl",
        "theorem fromBytes : CoreDecode.program expectedSlots = observedProgram := decodedProgram.trans inMemory.symm",
        "theorem signed (rows : List (List HostMatrixSource.Coeff)) (ws : List HostMatrixSource.Weight)",
        "    (xs : List Int) (width : ∀ r ∈ rows, r.length = xs.length+1)",
        "    (yes : RuntimeVerdict.defaultCheck observedProgram observedEntry rows ws = some true) :",
        "    ¬ (∀ r ∈ rows, 0 ≤ value (HostMatrix.sourceRow r) xs) := by",
        "  rw [inMemory, entry] at yes",
        "  exact defaultInvocation rows ws xs width yes",
        "run_cmd checkNativeProofAxioms `LiveKernel.inMemory",
        "run_cmd checkNativeProofAxioms `LiveKernel.fromBytes",
        "run_cmd checkNativeProofAxioms `LiveKernel.signed",
        "end LiveKernel"]
    for label, target in [("opcode", "add_at"), ("operands", "greater"),
                          ("arguments", "contradiction"), ("branch", "greater")]:
        result = subprocess.run([binary, label], capture_output=True, text=True, check=True)
        if result.stderr.strip() != "Core validator accepted " + label:
            raise ValueError("missing Core validator result for " + label)
        k = ids[target]
        module += [f"namespace Changed_{label}", result.stdout,
            f"theorem wellTyped : observedFn{k}.valid actualSignatures = true := by decide +kernel",
            "theorem different : observedProgram ≠ actualTyped := by",
            f"  apply CoreMemory.different (id := {k})",
            "  decide +kernel",
            f"run_cmd checkNativeProofAxioms `Changed_{label}.different", f"end Changed_{label}"]
    result = subprocess.run([binary, "callee"], capture_output=True, text=True)
    if (not result.returncode or "Core validator accepted callee" not in result.stderr
            or "unexpected reachable function main::different_greater" not in result.stderr):
        raise ValueError("alternate valid callee did not fail the reachability check: " + result.stderr)
    (where / "LiveKernel.lean").write_text("\n".join(module) + "\n")
    subprocess.run([lean, "-j2", "-DwarningAsError=true", "-o", "LiveKernel.olean", "LiveKernel.lean"],
                   cwd=where, env=env, check=True)
    subprocess.run([checker, "LiveKernel"], cwd=where, env=env, check=True)
    print("Independently matched the borrowed interpreter's four reachable typed functions and entry ID, "
          "proved their matrix theorem, distinguished four well-typed program changes and refused a fifth callee.",
          flush=True)
