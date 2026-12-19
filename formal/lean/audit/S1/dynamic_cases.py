"""Bind dynamic checked loans to complete rules-2 rows and release identities."""

import json

import flow_controls
import projection_terms


# Changed digests are one-based. Give concrete integers in the failing
# row's binder order, with placeholders for list and flag binders. In the
# stalled cases the extra byte isolates termination from indexing safety.
LARGER = (b"[u8; 3]", b"[u8; 4]")
CASES = (
    ("Branch", 1, "21de1d6cdb7c3664c361a2d8ba2f103eb48963414681171a92558a88ffca2d37", (
        ("Guard", [(b"i < 3", b"i < 4")], [1], "main::fill#s2.bounds.1", [0, 3, 0]),
    )),
    ("Loop", 5, "85704ecc732c8bee66bcae1bea6f40e68a2fb05b7c0ccf11a10306f5c5d3a527", (
        ("Entry", [(b"i <= 3", b"i <= 4")], [1, 2, 3, 4, 5],
         "main::fill#s1.invariant_entry.1", [0, 4, 4]),
        ("Range", [(b"n <= 3", b"n <= 4")], [1, 2, 3, 4, 5],
         "main::fill#s5.bounds.1", [0, 3, 3, 0, 4, 0, 3, 3]),
        ("Underflow", [(b"n - 1", b"n - 2")], [2, 3, 4, 5],
         "main::fill#s3.overflow.1", [0, 1, 1, 0, 1, 0]),
        ("Zero", [LARGER, (b"n - 1", b"n - 0")], [1, 2, 3, 4, 5],
         "main::fill#s1.termination.1", [0, 1, 1, 0, 1, 0, 1, 1, 1, 3, 0]),
    )),
    ("Recursion", 4, "6c24cc653713ef826c40eb12dfcc02e048e86fe1fd04706ae968b2fd1c8fc841", (
        ("Range", [(b"i <= 3", b"i <= 4")], [1, 2, 3, 4],
         "main::fill#s3.bounds.1", [0, 4, 0, 3]),
        ("Underflow", [(b"i - 1", b"i - 2")], [1, 2, 3, 4],
         "main::fill#s2.overflow.1", [0, 1, 0]),
        ("Zero", [LARGER, (b"i - 1", b"i - 0")], [1, 2, 3, 4],
         "main::fill#s5.termination.1", [0, 1, 0, 1, 1, 3, 0]),
    )),
    ("Window", 4, "01645a6a2be8d54f9b396d9d4acf58a2e4cb9a3ceba6f823ff703b84a9cae2b8", (
        ("Empty", [(b"i..3", b"i..2")], [2, 3, 4],
         "main::fill#s3.precondition.1", [0, 2, 0, 2, 2]),
    )),
    ("Windows", 8, "21c59b18b51b40f8b289bbf070e887eb7a9744eb35d9e73383f15dd31988aac1", (
        ("High", [(b"n..3", b"n..4")], [3, 4, 6, 7, 8],
         "main::fill#s5.bounds.2", [0, 1, 1, 0, 1, 0, 0, 0]),
    )),
    ("Descent", 7, "af96b6a2deacaa63111687f088b53a16cbfc452e76fe0cfa84b82536868d79da", (
        ("Store", [(b"a[0]", b"a[1]")], [1], "main::put#s0.bounds.1", [0]),
        ("Empty", [(b"j..3", b"j..2")], [3, 4, 5, 6, 7],
         "main::fill#s4.precondition.1", [0, 3, 0, 2, 2, 2]),
    )),
)
MODULES = [f"ObservedDynamic{case}" for case, *_ in CASES]
NAMES = [f"Dynamic.Cases.{case}.{name}" for case, *_ in CASES
         for name in ("source", "matched", "valid", "correct")]
CONTROLS = [f"Dynamic.Cases.{case}.{edit}.{name}" for case, _, _, edits in CASES
            for edit, *_ in edits for name in ("false_row", "rejected")]

HEADER = """import DynamicRelease

namespace Makoto.S1.Dynamic.Cases
open Windows NativeProof.CoreJson Projection
set_option maxRecDepth 50000
set_option maxHeartbeats 100000000
"""


def evidence(raw, info):
    from production import tree

    return f"""
private def witness : J := {tree(json.loads(raw))}
def bytes : CoreBytes.Bytes := ({len(raw)}, 0x{raw[::-1].hex()})
def program := (Dynamic.decode witness).getD ⟨0,0,.element,.branch 0⟩
def observed : Inventory := {projection_terms.inventory(info)}

private theorem encoded : CoreBytes.encode 64 witness = some bytes := by decide +kernel
private theorem parsed : Dynamic.decode witness = some program := by core_refl
theorem source : CoreBytes.Projected bytes Dynamic.decode program := ⟨64,witness,encoded,parsed⟩
theorem matched : Dynamic.Matches program observed := ⟨by core_refl, by decide +kernel⟩
"""


ACCEPT = """
theorem valid : Valid observed.rows := (Dynamic.matches_iff source matched).mpr (by decide +kernel)
theorem correct : ∀ q, CoreBytes.Projected bytes Dynamic.decode q → q.Correct :=
  Dynamic.released source matched valid
"""


def rejection(case, edit, info, failed, ints):
    i = [g["id"] for g in info["goals"]].index(failed)
    goal = info["goals"][i]
    if len(goal["binders"]) != len(ints):
        raise ValueError(f"counterexample does not match {failed}")
    # The last binder in each termination probe is the updated array.
    # At index 1 the helper has returned its actual stored byte.
    n = 1 if edit == "Store" else 4 if edit == "Zero" else 3
    lists = f"fun _ => List.replicate {n} 0"
    if edit == "Zero":
        lists = f"fun i => if i = {len(ints) - 1} then [0,3,0,0] else List.replicate 4 0"
    return f"""
private def probe : Row := {projection_terms.row(goal)}
private def sample : Env := {{
  ints := fun i => ({ints} : List Int)[i]?.getD 0
  flags := fun _ => true
  lists := {lists} }}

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
      | exact zero_bytes {n}
      | decide +kernel

theorem rejected :
    ¬ Valid observed.rows ∧ bytes ≠ {case}.bytes ∧ observed.rows ≠ {case}.observed.rows ∧
    ¬ Dynamic.Matches program {case}.observed :=
  Dynamic.refused {case}.source {case}.valid {case}.matched source matched (by decide +kernel)
"""


def generate(directory, exe, work, controls, kamotsu):
    from production import HERE, observe, verify_release

    spec = (HERE / "flow/main.spec.mkt").read_bytes()
    for case, count, digest, edits in CASES:
        src = (HERE / f"dynamic/{case.lower()}.mkt").read_bytes().replace(b"\r\n", b"\n")
        raw, info = observe(exe, work, src, spec, aggregate=True, flow_count=count)
        if info["core"] != "sha256:" + digest:
            raise ValueError(f"unexpected {case} Core identity")
        if kamotsu is not None:
            verify_release(kamotsu, raw, info, sources=(src, spec))
        print(f"Observed {info['core']} with {len(raw)} bytes and {count} {case} goals", flush=True)
        text = HEADER + f"\nnamespace {case}\n" + evidence(raw, info) + ACCEPT
        if controls:
            for edit, replacements, changes, failed, ints in edits:
                candidate = src
                for old, new in replacements:
                    if candidate.count(old) != 1:
                        raise ValueError(f"missing or repeated mutation site for {case}.{edit}")
                    candidate = candidate.replace(old, new)
                altered, goals = observe(exe, work, candidate, spec, aggregate=True, flow_count=count)
                flow_controls.compare_rows(info, goals, changes)
                if kamotsu is not None:
                    verify_release(kamotsu, altered, goals, sources=(candidate, spec), open_ids=(failed,))
                text += f"\nnamespace {edit}\n" + evidence(altered, goals)
                text += rejection(case, edit, goals, failed, ints) + f"\nend {edit}\n"
        text += f"\nend {case}\n\nend Makoto.S1.Dynamic.Cases\n"
        (directory / f"ObservedDynamic{case}.lean").write_bytes(text.encode("utf-8"))
