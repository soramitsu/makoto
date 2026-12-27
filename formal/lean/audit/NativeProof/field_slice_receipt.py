"""Audit both nested Copy claims from their signed direct rows and released evidence."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import mixed_receipt as mixed
import receipt_identity as identity

S1 = Path(__file__).resolve().parent.parent / "S1"
sys.path.insert(0, str(S1))
try:
    import nested_loans as loans
finally:
    sys.path.pop(0)

BINDERS = ["x0_p", "t0_0", "t1_0", "t2_0", "t3_0", "t4_0"]
CARRIERS = [["named", "main", "Pair"], *(["Int"] * 5)]
INCLUDED = [i not in (1, 7, 10, 16) for i in range(1, 17)]
WINDOWS = [(loans.FIRST, "f_left", 1, 2), (loans.SECOND, "f_right", 4, 5)]
ARR = mixed.dag.arr


def path(field):
    return ["proj", ["proj", ["var", 0], field], "f_bytes"]


def length(xs):
    return ["app", "Makoto.Seq.len", [xs]]


def original(info, definitions):
    if (sha256(identity.canonical(info)).hexdigest() != loans.PINS["Copy"]
            or sha256(definitions.encode()).hexdigest()
            != "41eb46c8455ff6e0e9a4644968d6293240127efb57098e27b005fb085add2c30"):
        raise ValueError("changed Copy declarations, Core or goal inventory")
    for g, (name, field, lo, hi) in zip(info["goals"][8:], WINDOWS, strict=True):
        claim = ["gt", length(["app", "Makoto.V2.list_slice",
                              [path(field), ["var", lo], ["var", hi]]]), ["int", "0"]]
        if (g["id"] != name or g["claim"] != claim or g["carriers"] != CARRIERS
                or g["binders"] != BINDERS or len(g["hyps"]) != 16):
            raise ValueError("wrong record projection, carriers or checked endpoint binders")
    if info["goals"][8]["hyps"] != info["goals"][9]["hyps"]:
        raise ValueError("the two Copy goals no longer share all sixteen premises")


def projected(hyps):
    """Reconstruct the ordered Lean facts, retaining both paths under H1."""
    def record(h, field):
        if (h[0] != "and" or h[1][0] != "and" or h[1][1] != ["eq", length(path(field)), ["int", "6"]]
                or h[1][2][0] != "forall" or h[2][0] != "and"):
            raise ValueError("missing unguarded length equality for " + field)
        return f".both (.both (.length Bounds.{field[2:]} 6) .skip) .skip"

    def atom(h):
        for i in range(1, 6):
            v = ["var", i]
            if h == ["and", ["le", ["int", "0"], v], ["le", v, ["int", "18446744073709551615"]]]:
                return f".bounded {i}"
            if h[:2] == ["eq", v] and h[2] in (["int", "0"], ["int", "2"]):
                return f".fixed {i} {h[2][1]}"
            if h == ["le", v, ["var", i+1]]:
                return f".ordered {i} {i+1}"
            for field in ("left", "right"):
                for op, strict in (("le", "false"), ("lt", "true")):
                    if h == [op, v, length(path("f_" + field))]:
                        return f".capped {i} Bounds.{field} {strict}"
        raise ValueError("unexpected Copy premise")

    h, *tail = hyps
    if h[0] != "and" or len(tail) != 15:
        raise ValueError("wrong conjunction or premise count")
    first = f'.both ({record(h[1], "f_left")}) ({record(h[2], "f_right")})'
    return ARR([first, *map(atom, tail)])


def observe(trace, g, ofuda, data, definitions, side):
    name, field, lo, hi = WINDOWS[side]
    row = ofuda["obligations"][8 + side]
    cert = json.loads(data)
    expected = {"id": name, "base": ofuda["base"], "goal": g["digest"]}
    # The test observer's historical expected.profile field is a fixed /3
    # string. Both authoritative profiles are checked from release bytes.
    if (row["id"] != name or row["goal"] != g["digest"]
            or row["evidence"] != identity.tagged("evidence", data)
            or cert != dict(expected, profile=identity.FIELD_SLICE, prepared=True,
                            translation="direct", weights=trace["weights"])
            or cert["prepared"] is not True or trace["selector"] != "direct"
            or any(trace["expected"][k] != v for k, v in expected.items())
            or trace["id"] != name or trace["digest"] != g["digest"]
            or trace["definitions"] != definitions or trace["statement"] != g["statement"]):
        raise ValueError("wrong Copy receipt or source binding")
    dag, = trace["dags"]
    before, after = trace["goal"], dag["goal"]
    a, b = BINDERS[lo], BINDERS[hi]
    original_claim = f"(Makoto.Seq.len (Makoto.V2.list_slice x0_p.{field}.f_bytes {a} {b})) > (0 : Int)"
    condition = f"((0 : Int) ≤ {a}) ∧ (({a} < {b}) ∧ ({b} ≤ (6 : Int)))"
    if (before["statement"] != g["statement"] or before["claim"] != original_claim
            or not before["statement"].endswith(original_claim)
            or after["statement"] != before["statement"].removesuffix(original_claim) + condition
            or after["claim"] != condition or after["binders"] != before["binders"]
            or after["hyps"] != before["hyps"] or len(after["hyps"]) != 16
            or dag["columns"] != [1, 2, 3, 4, 5] or dag["included"] != INCLUDED
            or dag["branches"] != trace["branches"]):
        raise ValueError("wrong prepared claim, ordered premises or scalar columns")
    matrices = [[[mixed.dag.integer(cell) for cell in r] for r in b] for b in trace["branches"]]
    if len(matrices) != 2 or any(len(m) != 21 or any(len(r) != 6 for r in m) for m in matrices):
        raise ValueError("changed branch count or rectangular signed row dimensions")
    for m, weights, call in zip(matrices, cert["weights"], trace["calls"], strict=True):
        if mixed.core.matrix(m, weights)[0] != call:
            raise ValueError("actual host input differs from released matrix and multipliers")
    return matrices, cert


def module(g, data, matrices, cert, ids, side, definitions):
    kernel = (f'⟨actual,{ids["contradiction"]},{ids["add_at"]},{ids["add_product"]},'
              f'{ids["greater"]},rfl,rfl,rfl,rfl⟩')
    branch_data = ARR(ARR(ARR(map(str, row)) for row in branch) for branch in matrices)
    names = " ".join(BINDERS + [f"h{i}" for i in range(1, 17)])
    flag, other = ("true", "false") if side else ("false", "true")
    checks = ("ordered", "signedRows", "canonical", "decoded", "routed", "profileChecked",
              "accepted", "wrongId", "trailing", "wrongSide", "originalClaim")
    return f"""import Matched
import audit.NativeProof.FieldSliceReceipt
import audit.NativeProof.EvidenceRoundtrip
import Makoto.V2
{definitions}

namespace Observed
open NativeProof NativeProof.EvidenceReplay NativeProof.FieldSlice NativeProof.FieldSlice.Receipt
set_option maxRecDepth 131072
set_option maxHeartbeats 16000000
private def kernel : DirectAffineGoal.Kernel := {kernel}
private def actualPremises : List Hyp := {projected(g["hyps"])}
theorem ordered : actualPremises = Bounds.hypotheses := rfl
private def observed : List Matrix := {branch_data}
theorem signedRows : MixedReceipt.pack 5 (Bounds.branches {flag} 6) = some observed := by
  decide +kernel
private def identity : Expected := ⟨EvidenceSource.fieldSlice,{mixed.digest(cert["base"])},
  {json.dumps(g["id"])},{mixed.digest(g["digest"])}⟩
private def bytes : Bytes := {ARR(map(str, data))}
private def cert : Cert :=
  ⟨identity,.direct,[],[],[],{ARR(ARR(map(str, ws)) for ws in cert["weights"])},true⟩
theorem canonical : EvidenceWire.canonical cert = some bytes := by decide +kernel
theorem decoded : EvidenceRead.read bytes = some cert :=
  EvidenceRoundtrip.read_canonical cert bytes rfl rfl canonical
theorem routed : prepared bytes = some cert := by
  unfold prepared
  rw [decoded]
  rfl
theorem profileChecked : cert.profile = EvidenceSource.fieldSlice ∧ cert.prepared = true :=
  Receipt.profile routed
theorem accepted : replay {flag} kernel identity bytes = some () := by
  unfold replay MixedReceipt.replayPrepared accept
  rw [routed,chosen]
  decide +kernel
theorem wrongId :
    replay {flag} kernel {{identity with id := "{WINDOWS[1-side][0]}"}} bytes = none := by
  unfold replay MixedReceipt.replayPrepared accept
  rw [routed]
  decide +kernel
theorem trailing : replay {flag} kernel identity (bytes ++ [32]) = none :=
  EvidenceRoundtrip.extended_rejected cert bytes [32] (by decide) canonical _ _ _ _ _
theorem wrongSide : replay {other} kernel identity bytes = none := by
  unfold replay MixedReceipt.replayPrepared accept
  rw [routed,chosen]
  decide +kernel

private def values (p : MakotoPkg.m_main.T_Pair) (a b c d e : Int) : Values where
  field k := if k = Bounds.left then p.f_left.f_bytes
    else if k = Bounds.right then p.f_right.f_bytes else []
  binder
    | 1 => a
    | 2 => b
    | 3 => c
    | 4 => d
    | 5 => e
    | _ => 0

theorem originalClaim : {g["statement"]} := by
  intro {names}
  let v := values {" ".join(BINDERS)}
  have original : Holds v actualPremises :=
    ⟨⟨⟨⟨h1.1.1.1,trivial⟩,trivial⟩,⟨⟨h1.2.1.1,trivial⟩,trivial⟩⟩,
      h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,trivial⟩
  rw [ordered] at original
  exact Receipt.checked accepted v original
{chr(10).join("run_cmd checkNativeProofAxioms `Observed." + name for name in checks)}
end Observed
"""


def build(work, tool, source, package, env):
    def stage(name):
        directory = work / name
        shutil.copytree(S1 / "fixture", directory, ignore=shutil.ignore_patterns("target", "Kamotsu.lock"))
        (directory / "src/main.mkt").write_bytes(source)
        (directory / "src/main.spec.mkt").write_bytes(b"")
        return directory

    def verify(directory):
        release = directory / "target/release"
        subprocess.run([tool, "verify", "--unreviewed", release / "arith.ofuda", release / "arith"],
                       cwd=directory, env=env, check=True)
        return loans.production.snapshot(directory, release)

    args = [tool, "build", "--release", "--unreviewed"]
    if package is None:
        package = stage("fixture")
        subprocess.run(args, cwd=package, env=env, check=True)
    if (package / "src/main.mkt").read_bytes() != source or (package / "src/main.spec.mkt").read_bytes():
        raise ValueError("source differs from the nested Copy fixture")
    baseline = verify(package)
    locked = stage("locked")
    (locked / "Kamotsu.lock").write_bytes(baseline["Kamotsu.lock"])
    subprocess.run([*args, "--locked"], cwd=locked, env=env, check=True)
    if verify(locked) != baseline:
        raise ValueError("changed lock, binary, Ofuda or receipt bytes on locked rebuild")
    print("Verified byte-identical locked Copy release and all ten receipts.", flush=True)
    return locked


def qualify(work, tool, harness, package, lean_bin, lean_path):
    subprocess.run(["bash", Path(__file__).with_name("lowering.sh"), "field_slice"], check=True)
    source = (loans.SOURCE / "main.mkt").read_bytes()
    definitions = (loans.SOURCE / "Definitions.lean.inc").read_text()
    observer = loans.production.observer(work, S1 / "production.rs", False,
                                          extra_crates=("makoto_core", "serde_json"))
    raw, info = loans.production.observe(observer, work, source, b"", aggregate=True,
                                          flow_count=10, definitions=definitions)
    original(info, definitions)
    native = dict(os.environ, PATH=str(work / "empty"), ELAN_HOME=str(work / "absent"),
                  KAMOTSU_EVIDENCE_CACHE="off", KAMOTSU_JOBS="1")
    pkg = build(work, tool, source, package, native)
    archive = pkg / "target/release/arith.ofuda"
    bundle = archive.with_suffix(".evidence")
    ofuda = json.loads(archive.read_bytes())
    inventory = {"definitions": definitions, "statements": [(g["id"], g["statement"]) for g in info["goals"]]}
    count = identity.check(ofuda, inventory, lambda key: (bundle / key).read_bytes())
    if (count != 10 or ofuda["core"] != identity.tagged("core", raw)
            or ofuda["toolchain"]["saniwa_profile"] != identity.PROFILE_4
            or ofuda["assumptions"] or any(r["axioms"] or r["depends_on"] for r in ofuda["obligations"])
            or ofuda["summary"] != {"assumed": 0, "open": 0, "proved": 10, "total": 10}):
        raise ValueError("wrong Copy program, profile, assumptions or obligation status")
    kernel = None
    for side, g in enumerate(info["goals"][8:]):
        receipt = ofuda["obligations"][8 + side]["evidence"]
        evidence = bundle / identity.file_key(receipt)
        data = evidence.read_bytes()
        output = work / f"trace{side}.json"
        env = dict(native, MAKOTO_AUDIT_PACKAGE=str(pkg), MAKOTO_AUDIT_GOAL=g["id"],
                   MAKOTO_AUDIT_EVIDENCE=str(evidence), MAKOTO_AUDIT_TRACE=str(output))
        subprocess.run([harness, "--ignored", "--exact", mixed.dag.TEST], cwd=work, env=env, check=True)
        trace = json.loads(output.read_bytes())
        matrices, cert = observe(trace, g, ofuda, data, definitions, side)
        if kernel is None:
            kernel = trace["kernel"]
            mixed.core.check_core_pin(identity.canonical(kernel))
            bodies, ids = mixed.core.declaration(kernel["fns"])
            (work / "Matched.lean").write_text(mixed.CORE_HEADER + bodies)
        if trace["kernel"] != kernel:
            raise ValueError("different embedded checkers across the two traces")
        unit = module(g, data, matrices, cert, ids, side, definitions)
        (work / f"Field{side}.lean").write_text(unit)
        print(f'Observed {g["id"]}, {g["digest"]}, {len(data)} canonical bytes, evidence {receipt}.', flush=True)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(work), str(lean_path)]))
    for name in ("Matched", "Field0", "Field1"):
        print(f"Checking {name}", flush=True)
        subprocess.run([lean_bin / "lean", "-j1", "-s", "131072", "-DwarningAsError=true",
                        "-o", name + ".olean", name + ".lean"], cwd=work, env=env, check=True)
        subprocess.run([lean_bin / "leanchecker", name], cwd=work, env=env, check=True)
    print("Both original Copy claims checked from four direct branches and their canonical receipts.")
    print("Rejected changed IDs, appended bytes and exchanging the two fields' branch matrices.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kamotsu", type=Path, help="matching release compiler")
    parser.add_argument("--harness", type=Path, help="matching kamotsu library test executable")
    parser.add_argument("--lean-bin", type=Path, help="Lean and leanchecker directory")
    parser.add_argument("--lean-path", type=Path, default=mixed.core.FORMAL / ".lake/build/lib/lean")
    parser.add_argument("--package", type=Path, help="verify and independently rebuild an existing Copy package")
    parser.add_argument("--output", type=Path, help="keep releases, traces and Lean witnesses in a new directory")
    args = parser.parse_args()
    tool = (args.kamotsu or mixed.release_compiler()).resolve(strict=True)
    harness = (args.harness or mixed.dag.cargo_executable(
        ["test", "--release", "--locked", "--offline", "-p", "kamotsu", "--lib", "--no-run"], "lib")
    ).resolve(strict=True)
    lean_bin = args.lean_bin or Path(subprocess.check_output(
        ["lake", "env", "which", "lean"], cwd=mixed.core.FORMAL, text=True).strip()).parent
    with tempfile.TemporaryDirectory(prefix="makoto-field-receipt-") as tmp:
        frozen = []
        for target, name in ((tool, "kamotsu"), (harness, "test-harness")):
            private = Path(tmp).resolve() / name
            shutil.copy2(target, private)
            private.chmod(0o555)
            digest = sha256(private.read_bytes()).hexdigest()
            print(f"Frozen {name} sha256 {digest}", flush=True)
            frozen.append((private, digest))
        work = (args.output or Path(tmp) / "run").resolve()
        work.mkdir()
        qualify(work, frozen[0][0], frozen[1][0], args.package.resolve(strict=True) if args.package else None,
                lean_bin.resolve(strict=True), args.lean_path.resolve(strict=True))
        if any(sha256(path.read_bytes()).hexdigest() != digest for path, digest in frozen):
            raise ValueError("compiler or observer changed during the audit")


if __name__ == "__main__":
    main()
