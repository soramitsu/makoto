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
# Exact production Defs, including the guarded descent proof inside replay.
DEFS = "fd62c1422a1bfb10176a16495a5cdb44611c32d2f5b688692cd7051296d0cc0b"
# The rules-2 digests include Defs. The four statements are byte-identical
# to those issued before Ukehi began printing the descent proof.
REFINEMENTS = {
    "view": "f2973668f554cb5c5f482576713257fbad63bc9b3bfe66af2a2ee8c5fcdf9856",
    "restore": "eaad6890a5e8b7b7cdd8298543fc8738eee9414d6f52f96abfc2b42307daaec3",
    "replay": "efc1b0ea7e2a67c917e717b48acf71c9c85830e244e32aefe3af6d9b549e6d17",
    "origin": "9d5c5b1ece36159c49a4c77bd825fc636d5b2e3fb4f442a058774d4a6d4b11ff",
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
    declaration, _ = rest.split("\n\n", 1)
    params, body = declaration.split(" : (List Int) → Option (List Int) :=\n  @dite ((List Int) → Option (List Int)) ")
    domain, _ = body.split(" (Classical.propDecidable _) (fun g0 => ")
    node = "MakotoPkg.m_kvstore.T_07b6669656c647323556e646f4e6f64657d"
    imports = "import Makoto.V2\nimport audit.NativeProof.AxiomCheck\n"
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
    # Check all production declarations verbatim, before introducing the
    # independent edge theorem used in the refinement proof of unwind.
    check = imports + source + "\nnamespace MakotoPkg\n" + proof + """
end MakotoPkg
run_cmd do
  checkNativeProofAxioms ``MakotoPkg.replayEdge
  checkNativeProofAxioms ``MakotoPkg.m_kvstore.sf_replay
"""
    inverted = imports + before + proof.replace("f_rest < m_kvstore", "f_rest > m_kvstore") + "\nend\nend MakotoPkg\n"
    # Let a child have the same depth as its parent, changing only the
    # incoming guard. The production decrease must then fail at its leaf.
    strict = "b0_r.f_depth < w0.f_depth"
    if declaration.count(strict) != 1:
        raise ValueError("expected the strict depth comparison in the emitted replay guard")
    weak = imports + source.replace(declaration, declaration.replace(strict, strict.replace("<", "≤")))
    # Reuse the precise emitted guard. The history step is false for arbitrary
    # inputs outside this domain, where replay returns its default value.
    check += f"""
namespace NativeProof.StoreOrigin
open MakotoPkg
def admitted {params} : Prop := {domain}
end NativeProof.StoreOrigin
"""
    check += (HERE / "StoreOrigin.lean.inc").read_text(encoding="utf-8")
    return check, inverted, weak


def main():
    with tempfile.TemporaryDirectory(prefix="kvstore-decrease-") as tmp:
        work = Path(tmp)
        checked, inverted, weak = witnesses(observe(work))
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
        for name, source in [("Inverted", inverted), ("Weak", weak)]:
            filename = f"{name}.lean"
            (work / filename).write_text(source)
            result = subprocess.run([*opts, filename], cwd=work, env=env, capture_output=True, text=True)
            line = source[:source.index("cases link : b0_n.f_rest")].count("\n") + 1
            if result.returncode != 1 or not re.search(rf"{name}\.lean:{line}:\d+: error: omega", result.stdout):
                raise RuntimeError(f"expected rejection of {name} at omega: {result.stdout}{result.stderr}")
    print("Checked production replay descent, weak and inverse controls, restoration at every key, "
          "conditional origin preservation, incorrect saved values and the original "
          "view, restore, replay and origin refinement statements.")


if __name__ == "__main__":
    main()
