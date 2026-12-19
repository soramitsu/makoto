"""Compare checked projected loans with complete rules-2 rows and releases."""

import json

import flow_controls
import loan_matrix
import projection_terms


PAIR_DEFS = """import Makoto.Prelude
import Makoto.Proof.Termination

namespace MakotoPkg
noncomputable section

structure m_main.T_Pair where
  f_left : Int
  f_right : Int
deriving DecidableEq
instance : Inhabited MakotoPkg.m_main.T_Pair :=
  ⟨({ f_left := (0 : Int), f_right := (0 : Int) } : MakotoPkg.m_main.T_Pair)⟩

end
end MakotoPkg
"""

# Compare every altered digest, even for goals that remain true.
CASES = (
    ("Fields", 4, "4ff8c0491ccdcb2132cc078357e4d405abbe0e219a46c64cc63eb8bb73e5dec1", (
        ("Left", b"a = 3;", b"a = 4;", [1, 2], "main::put#s2.postcondition.1"),
        ("Right", b"b = 7;", b"b = 6;", [1, 2], "main::put#s2.postcondition.2"),
        ("Wrong", b"p.left == 3", b"p.left == 7", [3], "main::fill#s1.postcondition.1"),
    )),
    ("Ranges", 10, "3a2046c6ae5800889fba243bbc2782ca30d04e63118e48670f8741158a4e1254", (
        ("First", b"a[0]", b"a[1]", [1, 2], "main::put#s0.bounds.1"),
        ("Second", b"b[0]", b"b[1]", [2], "main::put#s2.bounds.1"),
        ("Overlap", b"0..1", b"0..2", list(range(3, 11)), "main::fill#s2.disjoint.1"),
        ("Empty", b"0..1", b"0..0", list(range(3, 11)), "main::fill#s2.precondition.1"),
        ("Long", b"1..2", b"1..4", list(range(5, 11)), "main::fill#s1.bounds.2"),
        ("Reversed", b"1..2", b"2..1", list(range(5, 11)), "main::fill#s1.bounds.1"),
        ("Size", b"== 3", b"== 4", [10], "main::fill#s3.postcondition.1"),
    )),
)
MODULES = [f"Observed{case}" for case, *_ in CASES]
NAMES = [f"Projection.Cases.{case}.{name}" for case, *_ in CASES
         for name in ("source", "matched", "valid", "correct")]
CONTROLS = [f"Projection.Cases.{case}.{edit}.{name}" for case, _, _, edits in CASES
            for edit, *_ in edits for name in ("false_row", "rejected")]

HEADER = """import ProjectionRelease

namespace Makoto.S1.Projection.Cases
open Windows NativeProof.CoreJson
set_option maxRecDepth 50000
set_option maxHeartbeats 100000000
"""


def evidence(raw, info):
    from production import tree

    return f"""
private def witness : J := {tree(json.loads(raw))}
def bytes : CoreBytes.Bytes := ({len(raw)}, 0x{raw[::-1].hex()})
def program := (decode witness).getD (.fields ⟨0,0,0,0,0,0⟩)
def observed : Inventory := {projection_terms.inventory(info)}

private theorem encoded : CoreBytes.encode 64 witness = some bytes := by decide +kernel
private theorem parsed : decode witness = some program := by core_refl
theorem source : CoreBytes.Projected bytes decode program := ⟨64,witness,encoded,parsed⟩
theorem matched : Matches program observed := ⟨by core_refl,by decide +kernel⟩
"""


ACCEPT = """
theorem valid : Valid observed.rows := (matches_iff source matched).mpr (by decide +kernel)
theorem correct : ∀ q, CoreBytes.Projected bytes decode q → q.Correct :=
  released source matched valid
"""


# Supply concrete environments independently of the compiler's solver. The
# second store sees the updated first slice. The final row needs both
# returned slices and the whole array after the two splices.
MODELS = {
    "Left": "ints := fun i => ([0,0,4,7] : List Int)[i]?.getD 0",
    "Right": "ints := fun i => ([0,0,3,6] : List Int)[i]?.getD 0",
    "Wrong": """ints := fun i => if i = 1 then 3 else 7
  pairs := fun i => if i = 3 then (3,7) else (0,0)""",
    "First": "lists := fun _ => [0]",
    "Second": "lists := fun i => if i = 3 then [3] else [0]",
    "Overlap": (0, 2, 1, 2),
    "Empty": (0, 0, 1, 2),
    "Long": (0, 1, 1, 4),
    "Reversed": (0, 1, 2, 1),
    "Size": (0, 1, 1, 2),
}


def rejection(case, edit, info, failed):
    i = [g["id"] for g in info["goals"]].index(failed)
    model = MODELS[edit]
    if isinstance(model, tuple):
        model = f"""ints := fun i => ({[0, *model]} : List Int)[i]?.getD 0
  lists := fun i => List.replicate (if i = 5 ∨ i = 6 then 1 else 3) 0"""
    return f"""
private def probe : Row := {projection_terms.row(info["goals"][i])}
private def sample : Env := {{
  {model} }}

theorem false_row :
    observed.rows[{i}]? = some probe ∧ probe.id = "{failed}" ∧ ¬ probe.valid := by
  refine ⟨rfl,rfl,?_⟩
  intro h
  refine (show ¬ probe.claim.eval sample 0 from ?_) (h sample ?_)
  · simp only [probe,E.eval]
    decide +kernel
  · simp only [probe,holds_cons,holds_nil,E.eval]
    repeat' first
      | apply And.intro
      | exact zero_bytes 3
      | exact zero_bytes 1
      | exact singleton_byte (x := 3) (by simp [Word])
      | decide +kernel

theorem rejected :
    ¬ Valid observed.rows ∧ bytes ≠ {case}.bytes ∧ observed.rows ≠ {case}.observed.rows ∧
    ¬ Matches program {case}.observed :=
  refused {case}.source {case}.valid {case}.matched source matched (by decide +kernel)
"""


def generate(directory, exe, work, controls, kamotsu):
    from production import DEFINITIONS, HERE, observe, verify_release

    spec = (HERE / "flow/main.spec.mkt").read_bytes()
    for case, count, digest, edits in CASES:
        definitions = PAIR_DEFS if case == "Fields" else DEFINITIONS
        src = (HERE / f"projection/{case.lower()}.mkt").read_bytes().replace(b"\r\n", b"\n")
        raw, info = observe(exe, work, src, spec, aggregate=True, definitions=definitions, flow_count=count)
        if info["core"] != "sha256:" + digest:
            raise ValueError(f"unexpected {case} Core identity")
        if kamotsu is not None:
            verify_release(kamotsu, raw, info, sources=(src, spec), definitions=definitions)
        print(f"Observed {info['core']} with {len(raw)} bytes and {count} {case} goals", flush=True)
        text = HEADER + f"\nnamespace {case}\n" + evidence(raw, info) + ACCEPT
        if controls:
            if case == "Fields" and kamotsu is not None:
                loan_matrix.check_source(kamotsu, src.replace(b"&mut p.right", b"&mut p.left"), "E0660")
            for edit, old, new, changes, failed in edits:
                if src.count(old) != 1:
                    raise ValueError(f"missing or repeated mutation site for {edit}")
                candidate = src.replace(old, new)
                altered, goals = observe(exe, work, candidate, spec, aggregate=True,
                                         definitions=definitions, flow_count=count)
                flow_controls.compare_rows(info, goals, changes)
                if kamotsu is not None:
                    verify_release(kamotsu, altered, goals, sources=(candidate, spec),
                                   definitions=definitions, open_ids=(failed,))
                text += f"\nnamespace {edit}\n" + evidence(altered, goals)
                text += rejection(case, edit, goals, failed) + f"\nend {edit}\n"
        text += f"\nend {case}\n\nend Makoto.S1.Projection.Cases\n"
        (directory / f"Observed{case}.lean").write_bytes(text.encode("utf-8"))
