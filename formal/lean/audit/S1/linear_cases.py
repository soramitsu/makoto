"""Compare boxed moves, cleanup and unboxing with the production rules-2 inventory."""

import json
import flow_controls
import flow_terms
import loan_matrix


# Changed rows and concrete countermodels use the original declaration order.
CASES = (
    ("Split", 2, "2da42aeb0b3b1468ef03ba8e3332ae77d4830af55b8afceadf19d3ae9774e0a4", (
        ("Guard", b"assert n > 0;", b"assert n > 1;", [1],
         1, "main::split#s5.assert.1", [0, 0, 1, 1, 0, 0, 0]),
        ("Payload", b"4294967295", b"4294967294", [2],
         2, "main::split#s10.assert.1", [0, 4294967295, 0, 0, 4294967295, 4294967295]),
    )),
    ("Cycle", 3, "1b79c0b39326850beda1ca60ee80dcefc735591d65ad01eb951a8f7abab731cb", (
        ("Stall", b"count - 1", b"count - 0", [1, 2],
         1, "main::cycle#s3.termination.1", [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1]),
        ("Exit", b"count == 0", b"count == 1", [3],
         3, "main::cycle#s10.assert.1", [0] * 10),
    )),
    ("Recursion", 2, "4286e5f0b413190d5515fd342fa964967125166963678ce119a3fcdefe3878dc", (
        ("Stall", b"n - 1", b"n - 0", [1, 2],
         2, "main::descend#s3.termination.1", [0, 0, 1, 1, 1]),
        ("Underflow", b"n - 1", b"n - 2", [1, 2],
         1, "main::descend#s2.overflow.1", [0, 0, 1, 1]),
    )),
)
INVALID = {
    "Split": [(b"return *z;", b"return *x;", "E0650"), (b"return *z;", b"return *y;", "E0650")],
    "Cycle": [(b"right = t;", b"right = right;", "E0650")],
    "Recursion": [(b"keep(x, y)", b"keep(x, x)", "E0652")],
}
MODULES = [f"Linear{case}" for case, *_ in CASES]
NAMES = ["Linear." + name for name in """
clear_mem Owns.clear_slot Owns.add consume_mem consume_unique remove_live consume_exec
install_exec transfer_exec Owns.same_slots Exit.lift merge_sound walk_safe drained
project_owns project_clear project_put drop_value unbox_value move_value consume_value call_value
moved_at coverage checked projected released from_words Controls.transfers Controls.control
Controls.malformed Controls.positions
""".split()]
NAMES += [f"Linear.Cases.{case}.{name}" for case, *_ in CASES for name in
          ("projected", "matched", "observed_valid", "accepted")]
CONTROLS = [f"Linear.Cases.{case}.{edit}.{name}" for case, _, _, edits in CASES
            for edit, _, _, _, row, *_ in edits for name in (f"false_row_{row}", "rejected")]


HEADER = """import LinearRelease
namespace Makoto.S1.Linear.Cases
open Windows NativeProof.CoreJson Bridge
set_option maxRecDepth 50000
set_option maxHeartbeats 100000000
"""


def evidence(raw, info):
    from production import tree

    return f"""
private def witness : J := {tree(json.loads(raw))}
def bytes : CoreBytes.Bytes := ({len(raw)}, 0x{raw[::-1].hex()})
def ds : Linear.Table := (Linear.decode witness).getD []
def observed : Inventory := {flow_terms.inventory(info)}

private theorem encoded : CoreBytes.encode 64 witness = some bytes := by decide +kernel
private theorem parsed : Linear.decode witness = some ds := by core_refl

theorem projected : CoreBytes.Projected bytes Linear.decode ds := ⟨64,witness,encoded,parsed⟩
theorem matched : Mutable.Matches (ds.map Linear.erase) observed :=
  ⟨by core_refl,by decide +kernel⟩
"""


ACCEPT = """
theorem observed_valid : Valid observed.goals := by
  unfold observed
  flow_valid

theorem accepted : ∀ q, CoreBytes.Projected bytes Linear.decode q → Linear.Verified q :=
  Linear.released projected matched observed_valid
"""


def rejection(case, info, row, name, values):
    text = "\nprivate abbrev bad := observed\n" + flow_controls.counterexample(info, row, name, values)
    return text + f"""
theorem rejected :
    CoreBytes.Projected bytes Linear.decode ds ∧ Mutable.Matches (ds.map Linear.erase) observed ∧
    bytes ≠ {case}.bytes ∧ ¬ Valid observed.goals ∧
    ¬ Mutable.Matches (ds.map Linear.erase) {case}.observed := by
  have failed : ¬ Valid observed.goals :=
    fun ok => false_row_{row}.2.2 (ok _ (List.mem_of_getElem? false_row_{row}.1))
  refine ⟨projected,matched,by decide +kernel,failed,?_⟩
  intro stale
  exact failed ((Option.some.inj (stale.raw.symm.trans matched.raw)) ▸ observed_valid)
"""


def changed(src, old, new):
    if src.count(old) != 1:
        raise ValueError(f"missing or repeated linear edit site {old!r}")
    return src.replace(old, new)


def generate(directory, exe, work, controls, kamotsu):
    from production import HERE, observe, verify_release

    spec = (HERE / "flow/main.spec.mkt").read_bytes()
    for case, count, digest, edits in CASES:
        src = (HERE / f"linear/{case.lower()}.mkt").read_bytes().replace(b"\r\n", b"\n")
        raw, info = observe(exe, work, src, spec, flow=True, flow_count=count)
        if info["core"] != "sha256:" + digest:
            raise ValueError(f"unexpected {case} Core identity")
        if kamotsu is not None:
            verify_release(kamotsu, raw, info, sources=(src, spec))
        print(f"Observed {info['core']} with {len(raw)} bytes and {count} linear {case} goals", flush=True)
        text = HEADER + f"\nnamespace {case}\n" + evidence(raw, info) + ACCEPT
        if controls:
            for edit, old, new, changes, row, name, values in edits:
                candidate = changed(src, old, new)
                altered, goals = observe(exe, work, candidate, spec, flow=True, flow_count=count)
                flow_controls.compare_rows(info, goals, changes)
                if kamotsu is not None:
                    verify_release(kamotsu, altered, goals, sources=(candidate, spec), open_ids=(name,))
                text += f"\nnamespace {edit}\n" + evidence(altered, goals)
                text += rejection(case, goals, row, name, values) + f"\nend {edit}\n"
            if kamotsu is not None:
                for old, new, code in INVALID[case]:
                    loan_matrix.check_source(kamotsu, changed(src, old, new), code)
        text += f"\nend {case}\n\nend Makoto.S1.Linear.Cases\n"
        (directory / f"Linear{case}.lean").write_bytes(text.encode("utf-8"))
