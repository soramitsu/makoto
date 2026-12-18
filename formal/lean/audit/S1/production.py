"""Render a Lean witness from checked 0.2 Core, raw Ukehi terms and rule-2 statements."""

import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(HERE.parent / "NativeProof"))
sys.path.insert(0, str(ROOT / "formal/native/windows"))
try:
    from core_link import tree
    from linked_goals import observer, verified_statements
    from receipt_identity import canonical, tagged
finally:
    del sys.path[:2]

# Only the checked arithmetic vocabulary may be inserted as theorem types.
# Lean additionally reconstructs the complete spelling from the projection.
SYNTAX = re.compile(r"(?:[0-9]+|[ ()+,=:∀≤→∧\n]|x0_x|x0_y|t0_0|h[1-5]|Int)+")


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
    verified_statements((work / "definitions.txt").read_text(encoding="utf-8"), rows)
    if len(rows) != 2 or not all(SYNTAX.fullmatch(statement) for _, _, statement in rows):
        raise ValueError("unexpected theorem inventory or syntax")
    return raw, info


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
    return f"""
private def witness : J := {tree(json.loads(raw))}
def raw : CoreBytes.Bytes := ({len(raw)}, 0x{raw[::-1].hex()})
private def model : Program := ⟨{str(bool(left)).lower()}, {str(bool(right)).lower()}, {limit}⟩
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
"""


def accepted(info):
    overflow, post = (g["statement"] for g in info["goals"])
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
    overflow, post = (g["statement"] for g in info["goals"])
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


def generate(directory, release=False, controls=False, *, root=ROOT):
    """Generate Observed.lean in the caller's isolated Lean build directory."""
    base = HERE / "fixture/src"
    src = (base / "main.mkt").read_bytes()
    spec = (base / "main.spec.mkt").read_bytes()
    with tempfile.TemporaryDirectory(prefix="production-core-") as temp:
        work = Path(temp)
        exe = observer(work, HERE / "production.rs", release, execution=True, root=root)
        raw, info = observe(exe, work, src, spec)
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
            for label, left, right, bound in (
                    ("Commuted", 1, 0, 4294967295),
                    ("Repeated", 0, 0, 4294967295),
                    ("Weakened", 0, 1, 4294967296)):
                candidate = src.replace(b"x + y", f"{'xy'[left]} + {'xy'[right]}".encode())
                contract = spec.replace(b"4294967295", str(bound).encode())
                altered, goals = observe(exe, work, candidate, contract)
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
