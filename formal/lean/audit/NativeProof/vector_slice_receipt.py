"""Prove the nonempty vector slice from the original facts and the released bounds witness."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from evidence_decoder import MODULE, require
import mixed_receipt as mixed
import receipt_identity as identity
import vector_slice

S1 = Path(__file__).resolve().parent.parent / "S1"
sys.path.insert(0, str(S1))
try:
    import loan_regions as loans
finally:
    sys.path.pop(0)

GOAL = "main::fan#s5.precondition.2"


def original(info):
    if sha256(identity.canonical(info)).hexdigest() != loans.VECTOR_DIGESTS["Baseline"]:
        raise ValueError("changed vector fixture, Core or original obligation list")
    g = info["goals"][16]
    elems = ["proj", ["var", 1], "elems"]
    lo, hi = ["var", 4], ["var", 5]
    length = ["app", "Makoto.Seq.len", [elems]]
    window = ["app", "Makoto.V2.list_slice", [elems, lo, hi]]
    claim = ["gt", ["app", "Makoto.Seq.len", [window]], ["int", "0"]]
    facts = [["eq", length, ["int", "6"]], ["eq", lo, ["int", "2"]], ["eq", hi, ["int", "4"]]]
    if (g["id"] != GOAL or g["claim"] != claim or g["carriers"][1] != ["vector", "Int"]
            or g["carriers"][4:6] != ["Int", "Int"] or [g["hyps"][i-1] for i in (3, 10, 12)] != facts):
        raise ValueError("wrong binder, carrier, window, or interval premise")
    return g


def theorem(g, base, data, ids):
    kernel = (f'⟨actual,{ids["contradiction"]},{ids["add_at"]},{ids["add_product"]},'
              f'{ids["greater"]},rfl,rfl,rfl,rfl⟩')
    names = " ".join(g["binders"] + [f"h{i+1}" for i in range(len(g["hyps"]))])
    vec, lo, hi = (g["binders"][i] for i in (1, 4, 5))
    inputs = f"{vec} {lo} {hi}"
    return f"""import Matched
import audit.NativeProof.VectorSliceBounds
open NativeProof NativeProof.EvidenceReplay NativeProof.VectorSlice.Bounds
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
private def kernel : DirectAffineGoal.Kernel := {kernel}
private def expected : Expected := ⟨EvidenceSource.vectorSlice,{mixed.digest(base)},
  {json.dumps(g["id"])},{mixed.digest(g["digest"])}⟩
private def bytes : Bytes := {mixed.dag.arr(map(str, data))}
private def cert : Cert := ⟨expected,.bounds,[],[],[],[[1]],true⟩
deriving instance DecidableEq for Cert
private theorem readReceipt : EvidenceRead.read bytes = some cert := by decide +kernel
private theorem routed : prepared bytes = some cert := by
  unfold prepared
  rw [readReceipt]
  decide +kernel
theorem accepted_bytes : replay facts kernel expected bytes = some () := by
  unfold replay accept
  rw [routed,sufficient]
  decide +kernel
theorem wrong_id : replay facts kernel {{expected with id := "main::fan#s5.precondition.1"}} bytes = none := by
  unfold replay accept
  rw [routed]
  decide +kernel
theorem changed_bytes : replay facts kernel expected (bytes ++ [32]) = none := by decide +kernel
theorem missing_length : replay [(.equal,1,4),(.equal,2,5)] kernel expected bytes = none := by
  unfold replay accept
  rw [routed,missing_or_empty.1]
  decide +kernel
theorem empty_window :
    replay [(.equal,3,6),(.equal,1,4),(.equal,2,4)] kernel expected bytes = none := by
  unfold replay accept
  rw [routed,missing_or_empty.2.2.2]
  decide +kernel
theorem original_claim : {g["statement"]} := by
  intro {names}
  have valid := fromPremises {inputs} h3 h10 h12
  have certificate := checked facts kernel expected bytes accepted_bytes {inputs} valid
  exact certificate.2
run_cmd checkNativeProofAxioms `readReceipt
run_cmd checkNativeProofAxioms `routed
run_cmd checkNativeProofAxioms `accepted_bytes
run_cmd checkNativeProofAxioms `wrong_id
run_cmd checkNativeProofAxioms `changed_bytes
run_cmd checkNativeProofAxioms `missing_length
run_cmd checkNativeProofAxioms `empty_window
run_cmd checkNativeProofAxioms `original_claim
"""


def qualify(work, tool, package, runner, lean_path):
    vector_slice.constructors()
    source = MODULE.with_name("linear4").joinpath("vector_slice.rs").read_text()
    selected = vector_slice.lift(source.split("#[cfg(test)]")[0])
    if (vector_slice.HERE / "VectorSlice.lean").read_text().count(selected) != 1:
        raise ValueError("stale vector slice selection")
    rust = MODULE.read_text()
    require(rust[rust.index("Translation::Bounds => {"):rust.index("Translation::Relational => {")],
            '''Translation::Bounds => {
                if !ranges::establish(goal) {
                    return Err("integer bounds do not entail the claim".into());
                }
                Ok((vec![vec![vec![-1]]], None))
            }''')
    source = (S1 / "loan/main.mkt").read_bytes()
    observer = loans.production.observer(work, S1 / "production.rs", False,
                                          extra_crates=("makoto_core", "serde_json"))
    raw, info = loans.production.observe(observer, work, source, b"", aggregate=True, flow_count=18)
    g = original(info)
    native = dict(os.environ, PATH=str(work / "empty"), ELAN_HOME=str(work / "absent"),
                  KAMOTSU_EVIDENCE_CACHE="off", KAMOTSU_JOBS="1")
    if package is None:
        package = work / "fixture"
        shutil.copytree(S1 / "fixture", package, ignore=shutil.ignore_patterns("target", "Kamotsu.lock"))
        (package / "src/main.mkt").write_bytes(source)
        (package / "src/main.spec.mkt").write_bytes(b"")
        subprocess.run([tool, "build", "--release", "--unreviewed"], cwd=package, env=native, check=True)
    if (package / "src/main.mkt").read_bytes() != source or (package / "src/main.spec.mkt").read_bytes():
        raise ValueError("package source differs from the observed loan fixture")
    release = package / "target/release"
    archive = release / "arith.ofuda"
    subprocess.run([tool, "verify", "--unreviewed", archive, release / "arith"],
                   cwd=package, env=native, check=True)
    ofuda = json.loads(archive.read_bytes())
    inventory = {"definitions": loans.production.DEFINITIONS,
                 "statements": [(o["id"], o["statement"]) for o in info["goals"]]}
    bundle = archive.with_suffix(".evidence")
    count = identity.check(ofuda, inventory, lambda file: (bundle / file).read_bytes())
    if (count != 18 or ofuda["core"] != identity.tagged("core", raw)
            or ofuda["toolchain"]["saniwa_profile"] != identity.PROFILE_4):
        raise ValueError("unexpected release, profile or obligation inventory")
    row = ofuda["obligations"][16]
    data = (bundle / identity.file_key(row["evidence"])).read_bytes()
    ev = json.loads(data)
    if (row["id"] != GOAL or row["goal"] != g["digest"] or ev["profile"] != identity.VECTOR_SLICE
            or ev["translation"] != "bounds" or not ev["prepared"] or ev["weights"] != [[1]]):
        raise ValueError("unexpected vector slice receipt")
    core = mixed.core.core_bytes(mixed.core.runner(runner))
    bodies, ids = mixed.core.declaration(json.loads(core)["fns"])
    (work / "Matched.lean").write_text(mixed.CORE_HEADER + bodies)
    (work / "VectorReceipt.lean").write_text(theorem(g, ofuda["base"], data, ids))
    lean = Path(subprocess.check_output(["lake", "env", "which", "lean"],
                                        cwd=mixed.core.FORMAL, text=True).strip()).parent
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(work), str(lean_path),
                                                       str(mixed.core.FORMAL / ".lake/build/lib/lean")]))
    for name in ("Matched", "VectorReceipt"):
        subprocess.run([lean / "lean", "-DwarningAsError=true", "-o", name + ".olean", name + ".lean"],
                       cwd=work, env=env, check=True)
        subprocess.run([lean / "leanchecker", name], cwd=work, env=env, check=True)
    print(f"Verified {GOAL}, original goal {row['goal']}, {len(data)} bytes, evidence {row['evidence']}.")
    print("H3, H10 and H12 imply all three bounds. Rejected missing length, empty slice, wrong ID and changed bytes.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kamotsu", type=Path, help="matching native release compiler")
    parser.add_argument("--runner", type=Path, help="prebuilt native_kernel_audit")
    parser.add_argument("--package", type=Path, help="verify an existing release instead of building a new one")
    parser.add_argument("--lean-path", type=Path, default=mixed.core.FORMAL / ".lake/build/lib/lean")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="makoto-vector-receipt-") as tmp:
        qualify(Path(tmp).resolve(), (args.kamotsu or mixed.release_compiler()).resolve(strict=True),
                args.package.resolve(strict=True) if args.package else None, args.runner, args.lean_path.resolve())


if __name__ == "__main__":
    main()
