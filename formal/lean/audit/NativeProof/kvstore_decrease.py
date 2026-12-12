"""Check kvstore descent, preservation and four original Ukehi refinements."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
# Reviewed *unmodified* Defs, including UndoNode, its predicate, depth_of and replay.
DEFS = "7fcc9b144a3cd501e2d5601dfb9b620b8df50e167af3c4c67907b8defba6bf7c"
# Original goal digests from the 340-entry rules-2 coverage report.
REFINEMENTS = {
    "view": "e32e991c221724addc44e01a36943975f3be18260cc23e1cb552d71938749ae9",
    "restore": "35c0a38cb2db248e6c88122ac11e45fb673403f34e1aaa36d998f47d3a19eae8",
    "replay": "d0103a0401aba549be39c860a7e28ae5739cad37782e085ab4ce05ee95ae97b4",
    "origin": "672a32139a4e9caab9ddd97d070db00f14ab9acd3f8d7781ada6812d5d7daa25",
}


def observe(work):
    output = subprocess.check_output(
        ["cargo", "build", "--locked", "--offline", "--message-format=json", "-p", "makoto-front", "-p", "ukehi"],
        cwd=ROOT, text=True)
    libs = {msg["target"]["name"]: Path(f) for msg in map(json.loads, output.splitlines())
            if msg["reason"] == "compiler-artifact" for f in msg["filenames"] if f.endswith(".rlib")}
    cmd = ["rustc", "--edition=2021", "-Dwarnings", HERE / "kvstore_decrease.rs", "-o", work / "observe",
           "-L", f'dependency={libs["makoto_validate"].parent}']
    for name in ["makoto_front", "makoto_validate", "ukehi"]:
        cmd += ["--extern", f"{name}={libs[name]}"]
    subprocess.run(cmd, check=True)
    dirs = ["examples/0.2/kvstore/src", "std/collections/src", "std/text/src"]
    files = [file for directory in dirs for file in sorted((ROOT / directory).glob("*.mkt"))]
    raw = subprocess.check_output([work / "observe", work, *files])
    if hashlib.sha256(raw).hexdigest() != DEFS:
        raise ValueError("review the changed production kvstore declarations before checking descent")
    return raw.decode("utf-8")


def refinements(work):
    proofs = (HERE / "StoreView.lean.inc").read_text(encoding="utf-8")
    for item, expected in REFINEMENTS.items():
        digest, statement = (work / f"{item}.goal").read_bytes().decode("utf-8").split("\n", 1)
        slot = f"@{item}@"
        if digest != "sha256:" + expected or proofs.count(slot) != 1:
            raise ValueError(f"review the changed kvstore::{item} refinement or proof template")
        proofs = proofs.replace(slot, statement)
    return proofs


def witnesses(source):
    name = "def m_kvstore.sf_replay "
    before, rest = source.split(name)
    declaration, after = rest.split("\n\n", 1)
    params, body = declaration.split(" : (List Int) → Option (List Int) :=\n  @dite ((List Int) → Option (List Int)) ")
    domain, _ = body.split(" (Classical.propDecidable _) (fun g0 => ")
    node = "MakotoPkg.m_kvstore.T_07b6669656c647323556e646f4e6f64657d"
    prefix = "import Makoto.V2\nimport audit.NativeProof.AxiomCheck\n" + before
    # The theorem is independent of replay. Its only extra hypothesis is the
    # equality that the Some pattern provides when the branch is reached.
    proof = f"""theorem replayEdge {params}
    (g0 : {domain})
    (b0_n : {node}) (branch : x0_u = some b0_n) :
    0 ≤ m_kvstore.sf_depth_of x0_u ∧ m_kvstore.sf_depth_of b0_n.f_rest < m_kvstore.sf_depth_of x0_u := by
  have node := g0.2 b0_n branch
  have inv := node.2
  have bound := node.1.2.2.2.1
  rw [branch]
  unfold m_kvstore.sf_depth_of
  cases link : b0_n.f_rest <;> simp [link] at inv ⊢ <;> omega
"""
    # Instantiate the theorem at the actual call. Keep all terms, including
    # the domain, off-domain value and termination measure, unchanged.
    replay = declaration.replace("match m0 with", "match branch : m0 with").replace(
        "decreasing_by makoto_decreasing",
        "decreasing_by\n  exact Makoto.Termination.embedLast (replayEdge x0_m x0_u g0 b0_n branch)")
    check = prefix + proof + "\n" + name + replay + "\n\n" + after + """
run_cmd do
  checkNativeProofAxioms ``MakotoPkg.replayEdge
  checkNativeProofAxioms ``MakotoPkg.m_kvstore.sf_replay
"""
    inverted = prefix + proof.replace("f_rest < m_kvstore", "f_rest > m_kvstore") + "\nend\nend MakotoPkg\n"
    # Reuse the precise emitted guard. The history step is false for arbitrary
    # inputs outside this domain, where replay returns its default value.
    check += f"""
namespace NativeProof.StoreOrigin
open MakotoPkg
def admitted {params} : Prop := {domain}
end NativeProof.StoreOrigin
"""
    check += (HERE / "StoreOrigin.lean.inc").read_text(encoding="utf-8")
    return check, inverted


def main():
    with tempfile.TemporaryDirectory(prefix="kvstore-decrease-") as tmp:
        work = Path(tmp)
        checked, inverted = witnesses(observe(work))
        checked += "\n" + refinements(work)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([tmp, os.environ["LEAN_PATH"]]))
        opts = ["lean", "-DautoImplicit=false", "-Dlinter.unusedVariables=false",
                "-DmaxRecDepth=4096", "-DwarningAsError=true"]
        axioms = Path("audit/NativeProof/AxiomCheck.lean")
        (work / axioms).parent.mkdir(parents=True)
        (work / axioms).write_bytes((HERE / axioms.name).read_bytes())
        subprocess.run([*opts, "-o", axioms.with_suffix(".olean"), axioms], cwd=work, env=env, check=True)
        (work / "Descent.lean").write_text(checked)
        subprocess.run([*opts, "-o", "Descent.olean", "Descent.lean"], cwd=work, env=env, check=True)
        subprocess.run(["leanchecker", "Descent"], cwd=work, env=env, check=True)
        (work / "Inverted.lean").write_text(inverted)
        result = subprocess.run([*opts, "Inverted.lean"], cwd=work, env=env, capture_output=True, text=True)
        line = inverted[:inverted.index("cases link : b0_n.f_rest")].count("\n") + 1
        if result.returncode != 1 or not re.search(rf"Inverted\.lean:{line}:\d+: error: omega", result.stdout):
            raise RuntimeError(f"expected rejection of the inverted decrease at omega: {result.stdout}{result.stderr}")
    print("Checked replay descent and its inverse control, restoration at every key, "
          "conditional origin preservation, incorrect saved values and the original "
          "view, restore, replay and origin refinement statements.")


if __name__ == "__main__":
    main()
