"""Render a Lean witness from checked 0.2 Core, raw Ukehi terms and rule-2 statements."""

import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

import host_table

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(HERE.parent / "NativeProof"))
sys.path.insert(0, str(ROOT / "formal/native/windows"))
sys.path.insert(0, str(ROOT / "scripts"))
try:
    from core_link import tree
    from linked_goals import observer, verified_statements
    from receipt_identity import PROFILE_4, canonical, check as check_receipts, tagged
    from service_releases import release_files, snapshot
finally:
    del sys.path[:3]

# No package declarations participate in these goals.
DEFINITIONS = """import Makoto.Prelude
import Makoto.Proof.Termination

namespace MakotoPkg
noncomputable section

end
end MakotoPkg
"""

# Only the checked arithmetic vocabulary may be inserted as theorem types.
# Lean additionally reconstructs the complete spelling from the projection.
SYNTAX = re.compile(r"(?:[0-9]|[ ()+,=:∀≤→∧¬\n]|x0_x|x0_y|t0_0|h[1-5]|Int)+")


def observe(exe, work, implementation, specification):
    (work / "main.mkt").write_bytes(implementation)
    (work / "main.spec.mkt").write_bytes(specification)
    subprocess.run([exe, work, work], check=True)
    raw = (work / "core.json").read_bytes()
    info = json.loads((work / "inventory.json").read_bytes())
    if (canonical(json.loads(raw)) != raw or info["core"] != tagged("core", raw)
            or info["rules"] != 2):
        raise ValueError("unexpected Core bytes or rule version")
    rows = [(g["id"], g["digest"], g["statement"]) for g in info["goals"]]
    if (work / "definitions.txt").read_bytes() != DEFINITIONS.encode():
        raise ValueError("unexpected package definitions")
    verified_statements(DEFINITIONS, rows)
    if len(rows) != 8 or not all(SYNTAX.fullmatch(statement) for _, _, statement in rows):
        raise ValueError("unexpected theorem inventory or syntax")
    return raw, info


def verify_release(kamotsu: Path, raw: bytes, info: dict, *, sources=None, open_count=0):
    """Check cold native builds and verifier results, or a control's expected open goals."""
    tool = kamotsu.resolve(strict=True)
    goals = info["goals"]
    count = len(goals)
    source = {"definitions": DEFINITIONS, "statements": [(g["id"], g["statement"]) for g in goals]}
    expected = [(g["id"], g["class"], g["digest"]) for g in goals]
    with tempfile.TemporaryDirectory(prefix="s1-release-") as tmp:
        work = Path(tmp)
        env = {**os.environ, "PATH": str(work / "empty"), "ELAN_HOME": str(work / "absent"),
               "KAMOTSU_EVIDENCE_CACHE": "off", "KAMOTSU_JOBS": "2"}

        def run(pkg, *args, status=0):
            proc = subprocess.run([tool, "--message-format", "json", *args], cwd=pkg,
                                  env=env, input=b"", capture_output=True)
            if proc.returncode != status:
                raise RuntimeError(f"kamotsu {args}: {(proc.stdout + proc.stderr)[-2000:]!r}")
            return [json.loads(line) for line in proc.stdout.splitlines()]

        def only(records, kind):
            row, = [r for r in records if r["kind"] == kind]
            return row

        baseline = None
        for mode in ("ordinary", "locked"):
            pkg = work / mode
            shutil.copytree(HERE / "fixture", pkg, ignore=shutil.ignore_patterns("target", "Kamotsu.lock"))
            if sources is not None:
                (pkg / "src/main.mkt").write_bytes(sources[0])
                (pkg / "src/main.spec.mkt").write_bytes(sources[1])
            flags = []
            if baseline is not None:
                (pkg / "Kamotsu.lock").write_bytes(baseline["Kamotsu.lock"])
                flags = ["--locked"]
            records = run(pkg, "build", "--release", "--unreviewed", *flags, status=int(open_count > 0))
            cache = only(records, "witness-cache")
            if (cache["searches"] != count or cache["replays"] != count - open_count
                    or cache["cache_hits"] != 0 or cache["rejected"] != 0 or cache["profile"] != PROFILE_4):
                raise ValueError(f"{mode} unexpected proof search or witness replay counts")
            if open_count:
                errors = [r for r in records if r["kind"] == "diagnostic" and r["severity"] == "error"]
                missing = [r["message"].split("`")[1] for r in errors if r["code"] == "K0201"]
                if (missing != [g["id"] for g in goals[:open_count]]
                        or [r["code"] for r in errors] != ["K0201"] * open_count + ["K0301"]
                        or any(r["kind"] == "release" for r in records)
                        or (pkg / "target/release").exists()):
                    raise ValueError("release did not fail for the expected open obligations")
                print(f"Native release refused with open goals {missing}", flush=True)
                return
            built = only(records, "release")
            directory, binary, cert = release_files(pkg, "arith", built)
            ofuda = json.loads(cert.read_bytes())
            rows = ofuda["obligations"]
            if (built["obligations"] != count or built["reviewed"] is not False
                    or ofuda["toolchain"]["saniwa_profile"] != PROFILE_4
                    or ofuda["toolchain"]["ukehi_rules"] != info["rules"]
                    or ofuda["core"] != info["core"] or ofuda["core"] != tagged("core", raw)
                    or ofuda["package_policy"]["verdict"] != "pass"
                    or ofuda["assumptions"] != []
                    or ofuda["summary"] != {"assumed": 0, "open": 0, "proved": count, "total": count}
                    or any(o["axioms"] or o["depends_on"] for o in rows)
                    or [(o["id"], o["class"], o["goal"]) for o in rows] != expected):
                raise ValueError(f"{mode} release differs from the observed obligations")
            check_receipts(ofuda, source, lambda key: (cert.with_suffix(".evidence") / key).read_bytes())
            verified = only(run(pkg, "verify", cert, binary, "--unreviewed"), "verify")
            if (verified["outcome"] != "accepted" or verified["reviewed"] is not False
                    or not (verified["ofuda"] == built["ofuda"] == tagged("ofuda", cert.read_bytes()))
                    or not (verified["artifact"] == built["artifact"] == ofuda["artifact"]["digest"]
                            == tagged("artifact", binary.read_bytes()))):
                raise ValueError(f"{mode} verification did not accept these release bytes")
            current = snapshot(pkg, directory)
            if baseline is not None and current != baseline:
                raise ValueError("locked rebuild changed the release bytes or lock")
            baseline = current
    print(f"Verified native {PROFILE_4} release, {count} receipts and identical locked rebuild", flush=True)


def quote(text):
    if any(c != "\n" and not c.isprintable() for c in text):
        raise ValueError("unsupported control character")
    return json.dumps(text, ensure_ascii=False)


def terms(xs, render):
    return "[" + ", ".join(map(render, xs)) + "]"


def term(t):
    match t:
        case ["var", v] if type(v) is int and 0 <= v < 3:
            return f"(.var {v})"
        case ["int", n] if re.fullmatch(r"0|[1-9][0-9]*", n):
            return f"(.int {n})"
        case ["not", premise]:
            return f"(.neg {term(premise)})"
        case [op, a, b] if op in ("add", "le", "eq", "and"):
            name = "both" if op == "and" else op
            return f"(.{name} {term(a)} {term(b)})"
        case _:
            raise ValueError("unsupported term")


def inventory(info):
    def goal(g):
        return ("⟨" + ", ".join([quote(g["id"]), quote(g["class"]), terms(g["binders"], quote),
                                 terms(g["hyps"], term), term(g["claim"])]) + "⟩")
    names = terms(info["goals"], goal)
    texts = terms((g["statement"] for g in info["goals"]), quote)
    return f"⟨{info['rules']}, {names}, {texts}⟩"


def observation(raw, info, left, right, limit):
    examples = "\n".join(f"example : {g['statement']} := by decide +kernel" for g in info["goals"][2:])
    return f"""
private def witness : J := {tree(json.loads(raw))}
def raw : CoreBytes.Bytes := ({len(raw)}, 0x{raw[::-1].hex()})
private def model : Program := ⟨{str(bool(left)).lower()}, {str(bool(right)).lower()}, {limit}, by decide⟩
def inventory : Inventory := {inventory(info)}

private theorem encoded : CoreBytes.encode 64 witness = some raw := by decide +kernel
private theorem parsed : decode witness = some model := by core_refl
private theorem expected : inventory = reconstruct model := by core_refl
private theorem projected : CoreBytes.Projected raw decode model := ⟨64, witness, encoded, parsed⟩

theorem admitted : ∃ p, CoreBytes.Projected raw decode p := ⟨model, projected⟩

theorem observed_obligations (p : Program) (h : CoreBytes.Projected raw decode p) :
    inventory = reconstruct p ∧ (Valid inventory.goals ↔ AllGoals p) := by
  cases h.unique projected
  exact ⟨expected, check expected⟩

{examples}
"""


def accepted(info):
    overflow, post = (g["statement"] for g in info["goals"][:2])
    return f"""
private theorem overflow : {overflow} := by intros; omega

private theorem post : {post} := by intros; omega

theorem observed_valid : Valid inventory.goals :=
  (check expected).mpr
    ⟨fun x y ⟨hx,hy,pre⟩ => overflow x y hx hy pre,
      fun x y t ⟨hx,hy,pre⟩ eq fit => post x y t hx hy pre eq fit⟩

theorem observed (p : Program) (h : CoreBytes.Projected raw decode p) : AllGoals p :=
  (observed_obligations p h).2.mp observed_valid
"""


def rejected(info, wrong_operand):
    overflow, post = (g["statement"] for g in info["goals"][:2])
    y = 0 if wrong_operand else 1
    result = f"""
private theorem overflow_false : ¬ ({overflow}) := by
  intro ok
  have bad := ok 4294967295 {y} (by decide) (by decide) (by decide)
  omega

theorem invalid (p : Program) (h : CoreBytes.Projected raw decode p) : ¬ AllGoals p := by
  cases h.unique projected
  intro goals
  exact overflow_false (fun x y hx hy pre => goals.1 x y ⟨hx,hy,pre⟩)

theorem invalid_obligations : ¬ Valid inventory.goals :=
  fun h => invalid model projected ((check expected).mp h)
"""
    if wrong_operand:
        result += f"""
-- A witness against the postcondition even when addition fits.
example : ¬ ({post}) := by
  intro ok
  have bad := ok 1 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  omega
"""
    return result


def changes(raw):
    extra = json.loads(raw)
    extra["fns"].append(extra["fns"][5])
    spec = json.loads(raw)
    eq = spec["fns"][5]["ensures"][0]["prop"]["kind"]["Binary"]
    eq[0] = "Le"
    return f"""
-- Changing one coordinate while preserving the rest must fail even before
-- the statement proofs are considered.
example : {{inventory with rules := 1}} ≠ reconstruct model := by decide +kernel
example : {{inventory with goals := inventory.goals.drop 1}} ≠ reconstruct model := by decide +kernel
example : {{inventory with goals := inventory.goals ++ inventory.goals.take 1}} ≠ reconstruct model :=
  by decide +kernel
example : {{inventory with goals := inventory.goals.reverse}} ≠ reconstruct model := by decide +kernel
example : {{inventory with statements := inventory.statements.reverse}} ≠ reconstruct model :=
  by decide +kernel
example : {{inventory with goals := inventory.goals.map (fun g => {{g with hyps := g.hyps.drop 1}})}}
    ≠ reconstruct model := by decide +kernel
example : {{inventory with goals := inventory.goals.map (fun g => {{g with binders := g.binders.reverse}})}}
    ≠ reconstruct model := by decide +kernel

-- The schema is closed. An unaccounted function or clause cannot
-- silently become an additional premise of the theorem.
example : decode ({tree(extra)}) = none := by core_refl
example : decode ({tree(spec)}) = none := by core_refl
"""


def generate(directory, release=False, controls=False, *, root=ROOT, kamotsu=None):
    """Generate Observed.lean in the caller's isolated Lean build directory."""
    base = HERE / "fixture/src"
    src = (base / "main.mkt").read_bytes()
    spec = (base / "main.spec.mkt").read_bytes()
    with tempfile.TemporaryDirectory(prefix="production-core-") as temp:
        work = Path(temp)
        exe = observer(work, HERE / "production.rs", release, execution=True, root=root)
        raw, info = observe(exe, work, src, spec)
        host_table.generate(directory, json.loads((work / "hosts.json").read_bytes()), controls)
        if kamotsu is not None:
            verify_release(kamotsu, raw, info)
        text = """import Production
namespace Makoto.S1.Production
open NativeProof.CoreJson Windows
set_option maxRecDepth 50000
set_option maxHeartbeats 100000000
set_option linter.unusedVariables false
"""
        text += observation(raw, info, 0, 1, 4294967295) + accepted(info)
        if controls:
            text += changes(raw)
            for label, left, right, bound, open_count in (
                    ("Commuted", 1, 0, 4294967295, 0),
                    ("Repeated", 0, 0, 4294967295, 2),
                    ("Weakened", 0, 1, 4294967296, 1)):
                candidate = src.replace(b"x + y", f"{'xy'[left]} + {'xy'[right]}".encode())
                contract = spec.replace(b"4294967295", str(bound).encode())
                altered, goals = observe(exe, work, candidate, contract)
                if kamotsu is not None:
                    verify_release(kamotsu, altered, goals, sources=(candidate, contract), open_count=open_count)
                text += f"\nnamespace {label}\n" + observation(altered, goals, left, right, bound)
                text += accepted(goals) if label == "Commuted" else rejected(goals, label == "Repeated")
                text += f"""
example : inventory ≠ Makoto.S1.Production.inventory := by decide +kernel
example : CoreBytes.encode 64 witness ≠ some Makoto.S1.Production.raw := by decide +kernel
end {label}
"""
        text += "\nend Makoto.S1.Production\n"
        (directory / "Observed.lean").write_bytes(text.encode("utf-8"))
    print(f"Observed {info['core']} and {len(info['goals'])} ordered rules-2 statements", flush=True)
