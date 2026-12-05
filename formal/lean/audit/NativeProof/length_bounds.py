"""Re-prove signed constant-index bounds from exact or minimum array lengths."""
import argparse
from collections import Counter
from dataclasses import dataclass
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

import mixed_statement
import receipt_identity as identity
import signed_bounds as signed

LENGTH = "Makoto.Seq.len"


def length_binder(term):
    match term:
        case ["App", ["Const", "Makoto.Seq.len"], [["Var", binder]]] if type(binder) is int:
            return binder
    return None


def index(term):
    if term and term[:2] == ["Infix", "And"]:
        _, _, left, upper = term
        if upper[:2] != ["Infix", "Lt"] or left != ["Infix", "Le", ["Int", "0"], upper[2]]:
            return None
        lower = True
    else:
        upper, lower = term, False
    match upper:
        case ["Infix", "Lt", ["Int", numeral], rhs] if (binder := length_binder(rhs)) is not None:
            return binder, signed.mixed.dag.integer(numeral), lower
    return None


def render(term, names):
    match term:
        case ["App", ["Const", "Makoto.Seq.len"], [["Var", binder]]]:
            arg = mixed_statement.term(["Var", binder], names)
            return mixed_statement.Term(f"{LENGTH} {arg.text}", f'(.app (.const "{LENGTH}") [{arg.lean}])', False)
        case ["Infix", op, a, b] if op in ("Eq", "Le", "Ge", "Lt", "And"):
            x, y = render(a, names), render(b, names)
            return mixed_statement.Term(f"{x.operand()} {mixed_statement.SYMBOL[op]} {y.operand()}",
                                        f"(.infixOp .{op.lower()} {x.lean} {y.lean})", False)
        case _:
            return mixed_statement.term(term, names)


@dataclass
class Case:
    binder: str
    count: int
    minimum: bool
    changed_index: str
    wrong_column: str
    guard: bool
    hypothesis: str
    fact: str
    claim: str
    statement: str
    arguments: list[str]


def length_fact(term):
    match term:
        case ["Infix", "Eq" | "Ge" as op, lhs, ["Int", value]]:
            return length_binder(lhs), signed.mixed.dag.integer(value), op == "Ge"
        case ["Infix", "Le", ["Int", value], rhs]:
            return length_binder(rhs), signed.mixed.dag.integer(value), True
    return None


def selected(src, statement):
    goal = index(src["claim"])
    if goal is None:
        return None
    col, value, lower = goal
    if lower and value < 0:
        return None
    binders = dict(src["binders"])
    names = dict(zip(binders, src["names"], strict=True))
    if col not in binders or not binders[col].startswith("List "):
        return None
    claim = render(src["claim"], names)
    if src["statement"] != statement or statement.splitlines()[-1].strip() != claim.text:
        raise ValueError("raw length claim differs from the canonical printed conclusion")
    for minimum in (False, True):
        for pos, path, p in src["conjuncts"]:
            fact = length_fact(p)
            if fact is None:
                continue
            binder, count, is_minimum = fact
            if binder != col or is_minimum != minimum:
                continue
            if value >= count:
                continue
            if not 0 <= pos < src["premises"] or any(x not in (0, 1) for x in path):
                raise ValueError("invalid original hypothesis path")
            location = "h" + str(pos + 1) + "".join(".1" if x == 0 else ".2" for x in path)
            hyps = [f"h{i + 1}" for i in range(src["premises"])]
            other = next((i for i, kind in binders.items() if i != col and kind.startswith("List ")),
                         max(binders) + 1)
            length = ["App", ["Const", LENGTH], [["Var", col]]]
            end = ["Int", str(count)]
            bad_upper = ["Infix", "Lt", end, length]
            bad = ["Infix", "And", ["Infix", "Le", ["Int", "0"], end], bad_upper] if lower else bad_upper
            other_length = ["App", ["Const", LENGTH], [["Var", other]]]
            wrong = [*p[:2], end, other_length] if p[1] == "Le" else [*p[:2], other_length, end]
            return Case(names[col], count, minimum, render(bad, names).lean,
                        render(wrong, {**names, other: names.get(other, "unused")}).lean,
                        lower, location, render(p, names).lean, claim.lean,
                        statement, [*src["names"], *hyps])
    return None


def check_signed_coverage(definitions, cases):
    """Pin which source statements each known revision qualified."""
    metadata = {
        "sha256:56abb59af97608c1c67571acd145f3a6401ba8110ef0b71cacf575899ddd36fa": "metadata",
        "sha256:4b5c9668ae2de629cf55f1dcdfea6b1d0fd91aa5b4cf8410d803f27ce0216ebd": "bounded_metadata",
    }.get(definitions)
    if metadata is None:
        return
    exact = set()
    for name, sites in {
        "frame::in_place_and_prepared_frames_agree": (14, 16, 18),
        "frame::rejects_malformed_frames": (30, 37, 49, 61, 63, 68, 70, 75, 77, 82, 84),
        "sha2::compress": (63, 65, 67, 69, 71, 73, 75, 77, 134, 135, 139, 140, 144, 145, 149, 150, 154, 155, 159, 160),
        "sha512::compress": (51, 53, 55, 57, 59, 61, 63, 65, 122, 123, 127, 128, 132, 133, 137, 138, 142, 143, 147, 148),
        "simdutf8::utf8_cross_word_and_bounded_tail": range(1, 20, 2),
    }.items():
        exact.update(f"{name}#s{i}.bounds.1" for i in sites)
    for prefix in ("sha2", "sha512"):
        exact.update(f"{prefix}::compressed#d.spec_wf.{i}" for i in range(3, 18, 2))
    minimum = set()
    for name, sites in [(metadata, range(1, 7)), ("inspect_header", range(1, 7)), ("magic", range(2, 6))]:
        minimum.update(f"frame::{name}#d.spec_wf.{i}" for i in sites)
    for kind, expected in [(False, exact), (True, minimum)]:
        actual = {name for name, case, *_ in cases if case.minimum == kind}
        if actual != expected:
            raise ValueError(f"signed length coverage changed: missing {sorted(expected - actual)}, "
                             f"added {sorted(actual - expected)}")


def manifest(archive, ofuda, inventory):
    def load(key):
        return (archive.with_suffix(".evidence") / key).read_bytes()

    identity.check(ofuda, inventory, load)
    _, _, goals, base = identity.domain_inputs(inventory["definitions"], inventory["statements"], ofuda["toolchain"])
    statements = dict(inventory["statements"])
    digests = dict(goals)
    cases = []
    targets = set()
    for ob in ofuda["obligations"]:
        name = ob["id"]
        data = load(identity.file_key(ob["evidence"]))
        cert = json.loads(data)
        if cert["translation"] != "bounds":
            continue
        targets.add(name)
        source = inventory["selections"][name]
        c = selected(source, statements[name])
        if c:
            if cert["weights"] != [[1]] or source["matrices"] != [[["-1"]]]:
                raise ValueError(f"unexpected regenerated kernel call for {name}")
            cases.append((name, c, digests[name], data))
    if set(inventory["selections"]) != targets:
        raise ValueError("expected raw source for every released bounds certificate")
    check_signed_coverage(ofuda["definitions"], cases)
    return base, cases


CORE = """import Matched
import audit.NativeProof.LengthBoundReceipt
open NativeProof NativeProof.EvidenceReplay
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
"""


def proof(i, base, name, case, digest, data):
    arr = signed.mixed.dag.arr
    finish = "⟨result.1 rfl,result.2⟩" if case.guard else "result.2"
    premise = "(LengthMinimumReceipt.atMinimum p)" if case.minimum else "p"
    verifier = "LengthMinimumReceipt.verified" if case.minimum else "LengthBoundReceipt.verified"
    given = (f"({case.count} : Int) ≤ Makoto.Seq.len {case.binder}" if case.minimum
             else f"Makoto.Seq.len {case.binder} = ({case.count} : Int)")
    return f"""namespace Bound{i}
private def p : RawGround.Raw := {case.fact}
private def g : RawGround.Raw := {case.claim}
private def e : Expected := ⟨EvidenceSource.profile,{signed.mixed.digest(base)},{json.dumps(name)},{signed.mixed.digest(digest)}⟩
private def bytes : Bytes := {arr(map(str,data))}
theorem accepted : LengthBoundReceipt.replay {premise} g lengthKernel 2048 e bytes = some () :=
  LengthBoundReceipt.replay_one _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide +kernel) lengthKernelAccepted
theorem original : {case.statement} := by
  intro {' '.join(case.arguments)}
  have given : {given} := {case.hypothesis}
  have result := {verifier} {"p" if case.minimum else "_"} _ _ _ _ _ accepted
    (fun _ => Makoto.Seq.len {case.binder}) given
  exact {finish}
run_cmd checkNativeProofAxioms `Bound{i}.original
end Bound{i}
"""


def controls(i, base, name, case, digest, data):
    arr = signed.mixed.dag.arr
    premise = "(LengthMinimumReceipt.atMinimum p)" if case.minimum else "p"
    other = f"(LengthMinimumReceipt.atMinimum {case.wrong_column})" if case.minimum else case.wrong_column
    return f"""namespace Control{i}
private def p : RawGround.Raw := {case.fact}
private def g : RawGround.Raw := {case.claim}
private def e : Expected := ⟨EvidenceSource.profile,{signed.mixed.digest(base)},{json.dumps(name)},{signed.mixed.digest(digest)}⟩
private def bytes : Bytes := {arr(map(str,data))}
theorem past_end : LengthBoundReceipt.replay {premise} {case.changed_index} lengthKernel 2048 e bytes = none :=
  LengthBoundReceipt.rejected _ _ _ _ _ _ (by decide)
theorem wrong_array : LengthBoundReceipt.replay {other} g lengthKernel 2048 e bytes = none :=
  LengthBoundReceipt.rejected _ _ _ _ _ _ (by decide)
theorem changed_bytes : LengthBoundReceipt.replay {premise} g lengthKernel 2048 e (bytes ++ [32]) = none :=
  LengthBoundReceipt.append_rejected _ _ _ _ _ _ _ Bound{i}.accepted
end Control{i}
"""


def write_modules(work, ids, inventory, base, cases):
    (work / "SignedDefs.lean").write_text(inventory["definitions"])
    (work / "LengthKernel.lean").write_text(CORE + f"""
def lengthKernel : DirectAffineGoal.Kernel := {signed.kernel_term(ids)}
theorem lengthKernelAccepted : MixedReceipt.invoke lengthKernel 2048 [[-1]] [1] = true := by decide +kernel
run_cmd checkNativeProofAxioms `lengthKernelAccepted
""")
    header = """import SignedDefs
import LengthKernel
open NativeProof NativeProof.EvidenceReplay
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
"""
    fixed = [c for c in cases if not c[1].minimum]
    minimum = [c for c in cases if c[1].minimum]
    for start, group, name, check in [(0, fixed, "SignedLengths", "LengthControls"),
                                      (len(fixed), minimum, "MinimumLengths", "MinimumControls")]:
        import_min = "import audit.NativeProof.LengthMinimumReceipt\n" if group is minimum else ""
        (work / (name + ".lean")).write_text(import_min + header + "\n".join(
            proof(i, base, *c) for i, c in enumerate(group, start)))
        (work / (check + ".lean")).write_text("import " + name + "\n" + import_min + header + "\n".join(
            controls(i, base, *c) for i, c in enumerate(group, start)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--package", type=Path, required=True)
    parser.add_argument("--ofuda", type=Path, required=True)
    parser.add_argument("--harness", type=Path)
    parser.add_argument("--runner", type=Path)
    parser.add_argument("--lean-path", type=Path, default=signed.mixed.core.FORMAL / ".lake/build/lib/lean")
    args = parser.parse_args()
    archive = args.ofuda.resolve(strict=True)
    ofuda = json.loads(archive.read_bytes())
    evidence = archive.with_suffix(".evidence")
    targets = [o["id"] for o in ofuda["obligations"] if
               json.loads((evidence / identity.file_key(o["evidence"])).read_bytes())["translation"] == "bounds"]
    with tempfile.TemporaryDirectory(prefix="makoto-signed-lengths-") as tmp:
        work = Path(tmp).resolve()
        harness = shutil.copy2(args.harness or signed.mixed.dag.lib_test_harness(), work / "observer")
        ids_file, trace = work / "ids.json", work / "inventory.json"
        ids_file.write_text(json.dumps(targets))
        subprocess.run([harness, "--exact", identity.OBSERVER, "--ignored"], check=True,
                       env=dict(os.environ, MAKOTO_AUDIT_PACKAGE=str(args.package.resolve()),
                                MAKOTO_AUDIT_TRACE=str(trace), MAKOTO_AUDIT_GOALS=str(ids_file),
                                MAKOTO_AUDIT_SELECTOR="bounds"))
        inventory = json.loads(trace.read_bytes())
        base, cases = manifest(archive, ofuda, inventory)
        if not cases:
            raise ValueError("no signed constant-index bounds passed the structural screen")
        lean, env, ids = signed.prepare(work, args.lean_path, args.runner)
        write_modules(work, ids, inventory, base, cases)
        # The canonical generated definitions name unused proof binders in guarded recursion.
        # Keep their exact bytes and enable all other warning checks.
        subprocess.run([lean / "lean", "-Dlinter.unusedVariables=false", "-DwarningAsError=true",
                        "-o", "SignedDefs.olean", "SignedDefs.lean"], cwd=work, env=env, check=True)
        subprocess.run([lean / "leanchecker", "SignedDefs"], cwd=work, env=env, check=True)
        for module in ("LengthKernel", "SignedLengths", "LengthControls", "MinimumLengths", "MinimumControls"):
            signed.compile_module(lean, env, work, module)
        for minimum, label in [(False, "exact length"), (True, "minimum length")]:
            families = Counter(name.split("#")[0] for name, case, *_ in cases if case.minimum == minimum)
            print(f"Checked {sum(families.values())} {label} receipts among {len(targets)} bounds: "
                  f"{dict(sorted(families.items()))}.")


if __name__ == "__main__":
    main()
