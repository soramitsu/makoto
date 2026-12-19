"""Observe return, jump and recursive edges in production Core and Ukehi."""

import json

import flow_controls
import flow_terms


# One-based rows in Ukehi order. Each edit changes the indicated digests
# and must reopen just one goal. Values follow that goal's raw binder order.
CASES = (
    ("Rec", 4, "f6ef2fda1688c319c35f0819259c6503c1c839e113171d0bbd137979713e98eb", (
        ("Base", b"return 0;", b"return 1;", [1],
         1, "main::descend#s2.postcondition.1", [0, 1]),
        ("Stationary", b"n - 1", b"n - 0", [2, 3, 4],
         3, "main::descend#s4.termination.1", [1, 0, 1]),
        ("Negative", b"(n as int) - 1", b"(n as int) - 2", [3],
         3, "main::descend#s4.termination.1", [1, 0, 0]),
    )),
    # Seed two reaches an explicit continue at n = 1. The rank before
    # that edge must be nonnegative, while the rank after it may be -1.
    ("Jump", 5, "87bd055ebef6b14e0e8d92e482f963421f55d91838fd99093921338f153ebc61", (
        ("Continue", b"n - 1", b"n - 0", [2, 3, 4],
         4, "main::drain#s7.termination.1", [2, 2, 2, 1, 1, 2, 2]),
        ("Break", b"n = 0;", b"n = 1;", [5],
         5, "main::drain#s10.postcondition.1", [1, 1, 1, 1, 0, 1, 1, 1]),
        ("Negative", b"(n as int) - 1", b"(n as int) - 2", [4],
         4, "main::drain#s7.termination.1", [2, 2, 1, 1, 1, 0, 0]),
    )),
    ("Nested", 9, "2bbdac728521ae85c0c69633449d3c2ed34c85642eee502a4d4b513706b2e712", (
        ("Else", b"return 0;", b"return 1;", [2],
         2, "main::clear#s5.postcondition.1", [0, 0, 0]),
        ("OuterContinue", b"n = 0;\n                continue", b"n = 3;\n                continue",
         [7, 8], 8, "main::clear#s17.termination.1", [4, 4, 1, 3, 3, 3, 1, 0, 3, 1, 1, 3]),
        ("OuterBreak", b"n = 0;\n                break", b"n = 1;\n                break",
         [9], 9, "main::clear#s21.postcondition.1", [3, 3, 1, 2, 2, 2, 1, 0, 0, 2, 1, 0, 1, 2, 1]),
    )),
    # The left assignment creates x2_n before x3_n, but the right arm
    # breaks first. The surviving arm reaches the second break (ex1 = 2).
    ("Order", 2, "2a325169bfe34b5100591b41fe567ae9ff22a582b58c14b11c18a0648f12707a", (
        ("Survivor", b"n = 0;\n        } else", b"n = 1;\n        } else",
         [2], 2, "main::reset#s9.postcondition.1", [2, 2, 2, 1, 1, 1, 0, 2, 1]),
    )),
    # The loop's early return calls slot six from slot five. The helper
    # must also discharge its precondition at its own recursive call.
    ("Forward", 11, "64da519d699e33f192b4ae8035697847619742e9005e279ca98237ed944f3f21", (
        ("Argument", b"return finish(n)", b"return finish(0)",
         [4], 4, "main::begin#s5.precondition.1", [2, 2, 2, 1, 1]),
    )),
)
MODULES = ["ExtendedSupport", *(f"Extended{case}" for case, *_ in CASES)]
NAMES = ["Bridge.EdgeCases.weaken", "Bridge.EdgeCases.zero"] + [
    f"Bridge.EdgeCases.{case}.{thm}" for case, *_ in CASES for thm in
    ("projected", "allowed", "matched", "observed_valid", "accepted", "result")]
CONTROLS = [f"Bridge.EdgeCases.{case}.{edit}.{thm}" for case, _, _, edits in CASES
            for edit, _, _, _, row, *_ in edits for thm in (f"false_row_{row}", "rejected")]


SUPPORT = """import FlowExtended
namespace Makoto.S1.Bridge.EdgeCases

theorem weaken {g : Goal} (hs : List Term) (sub : hs ⊆ g.hyps)
    (valid : ∀ ρ, Holds hs ρ → g.claim.holds ρ) : g.valid :=
  fun ρ _ hyps => valid ρ fun t h => hyps t (sub h)

-- The procedure under test occupies slot five, immediately after the builtins.
theorem zero {ds : Table} (ok : Correct (program ds))
    (input : ((program ds).lookup 5).pre = fun s =>
      ∃ xs, s = initial xs ∧ xs.length = 1 ∧ (∀ x ∈ xs, wf x) ∧ clauses s none [])
    (output : ((program ds).lookup 5).post = fun s _ v =>
      wf v ∧ clauses s (some v) [.binary .eq .result (.num 0)])
    (x : Int) (range : wf x) :
    let p := program ds
    Terminates p (p.lookup 5).body (initial [x]) ∧
    (∃ t g, Run p (p.lookup 5).body (initial [x]) t (.ret 0) g ∧ g) ∧
    ∀ v, (∃ t g, Run p (p.lookup 5).body (initial [x]) t (.ret v) g) ↔ v = 0 := by
  have ready : ((program ds).lookup 5).pre (initial [x]) := by
    rw [input]
    exact ⟨[x],rfl,rfl,by simpa using range,by simp [clauses]⟩
  have value {t v} (postcond : ((program ds).lookup 5).post (initial [x]) t v) : v = 0 := by
    rw [output] at postcond
    simpa [eval,compute] using (postcond.2 _ List.mem_cons_self).2
  obtain ⟨term,t,v,g,run,checked,postcond⟩ := ok.total _ _ ready (total _ _)
  have returned := value postcond
  subst v
  refine ⟨term,⟨t,g,run,checked⟩,fun y => ⟨?_,?_⟩⟩
  · rintro ⟨u,h,exec⟩
    obtain ⟨w,same,spec⟩ := (ok.safe _ _ ready _ _ _ exec).2.resolve_left (by simp)
    cases same
    exact value spec
  · rintro rfl
    exact ⟨t,g,run⟩

end Makoto.S1.Bridge.EdgeCases
"""

HEADER = """import ExtendedSupport
namespace Makoto.S1.Bridge.EdgeCases
open Windows NativeProof.CoreJson
set_option maxRecDepth 50000
set_option maxHeartbeats 100000000
"""


def evidence(raw, info):
    from production import tree

    return f"""
private def witness : J := {tree(json.loads(raw))}
def bytes : CoreBytes.Bytes := ({len(raw)}, 0x{raw[::-1].hex()})
def ds : Table := (decodeFlow witness).getD []
def observed : Inventory := {flow_terms.inventory(info)}

private theorem encoded : CoreBytes.encode 64 witness = some bytes := by decide +kernel
private theorem parsed : decodeFlow witness = some ds := by core_refl

theorem projected : CoreBytes.Projected bytes decodeFlow ds := ⟨64,witness,encoded,parsed⟩
theorem allowed : Extended.allowed ds = true := by core_refl
theorem matched : Extended.Matches ds observed := ⟨by core_refl,by decide +kernel⟩
"""


def validity(case, info):
    text = """
theorem observed_valid : Valid observed.goals := by
  unfold observed
"""
    # Limit omega's case splits on guarded equalities. Lean checks each
    # selected hypothesis belongs to the actual, unabridged row.
    if case == "Nested":
        selected = ([1, 2, 4, 5], [], [5, 6, 8], [1, 20], [12, 13, 20], [11], [1, 22],
                    [12, 13, 22], [10, 12, 13, 14, 18, 29, 31, 32, 33])
    elif case == "Order":
        selected = ([2], [4, 6, 7, 8, 12, 16, 17, 19, 20, 21])
    else:
        return text + "  flow_valid\n"
    return text + selected_proof(info, selected)


def selected_proof(info, selected):
    """Prove the ordered rows from subsets of their original premises."""
    text = ""
    for goal, indices in zip(info["goals"], selected, strict=True):
        hs = flow_terms.items(flow_terms.term(goal["hyps"][i - 1], len(goal["binders"]))
                              for i in indices)
        text += f"""  refine valid_cons ?_ ?_
  · refine Makoto.S1.Bridge.EdgeCases.weaken {hs} (by decide +kernel) ?_
    simp [Holds, Term.holds, Term.val]
    all_goals intros
    all_goals omega
"""
    return text + "  simp [Valid]\n"


ACCEPT = """
theorem accepted : ∀ q, CoreBytes.Projected bytes decodeFlow q → Correct (program q) :=
  Extended.released projected allowed matched observed_valid

theorem result {q : Table} (read : CoreBytes.Projected bytes decodeFlow q)
    (x : Int) (range : wf x) :
    let p := program q
    Terminates p (p.lookup 5).body (initial [x]) ∧
    (∃ t g, Run p (p.lookup 5).body (initial [x]) t (.ret 0) g ∧ g) ∧
    ∀ v, (∃ t g, Run p (p.lookup 5).body (initial [x]) t (.ret v) g) ↔ v = 0 := by
  cases projected.unique read
  exact zero (accepted ds projected) (by core_refl) (by core_refl) x range
"""


def rejection(case, info, row, name, values):
    text = "\nprivate abbrev bad := observed\n" + flow_controls.counterexample(info, row, name, values)
    return text + f"""
theorem rejected :
    CoreBytes.Projected bytes decodeFlow ds ∧ Extended.allowed ds = true ∧
    Extended.Matches ds observed ∧ bytes ≠ {case}.bytes ∧
    observed.goals ≠ {case}.observed.goals ∧ ¬ Valid observed.goals ∧
    ¬ Extended.Matches ds {case}.observed := by
  have failed : ¬ Valid observed.goals :=
    fun ok => false_row_{row}.2.2 (ok _ (List.mem_of_getElem? false_row_{row}.1))
  have changed : observed.goals ≠ {case}.observed.goals :=
    fun same => failed (same.symm ▸ observed_valid)
  refine ⟨projected,allowed,matched,by decide +kernel,changed,failed,?_⟩
  intro wrong
  exact changed (Option.some.inj (matched.raw.symm.trans wrong.raw))
"""


def generate(directory, exe, work, controls, kamotsu):
    from production import HERE, observe, verify_release

    spec = (HERE / "flow/main.spec.mkt").read_bytes()
    # Separate modules bound memory during elaboration and kernel replay.
    (directory / "ExtendedSupport.lean").write_bytes(SUPPORT.encode("utf-8"))
    for case, count, digest, edits in CASES:
        src = (HERE / f"extended/{case.lower()}.mkt").read_bytes().replace(b"\r\n", b"\n")
        raw, info = observe(exe, work, src, spec, flow=True, flow_count=count)
        if info["core"] != "sha256:" + digest:
            raise ValueError(f"unexpected {case} Core identity")
        if kamotsu is not None:
            verify_release(kamotsu, raw, info, sources=(src, spec))
        print(f"Observed {info['core']} with {len(raw)} bytes and {count} {case} goals", flush=True)
        text = HEADER + f"\nnamespace {case}\n" + evidence(raw, info) + validity(case, info) + ACCEPT
        if controls:
            for edit, old, new, changes, row, name, values in edits:
                if src.count(old) != 1:
                    raise ValueError(f"missing or repeated mutation site for {edit}")
                candidate = src.replace(old, new)
                altered, goals = observe(exe, work, candidate, spec, flow=True, flow_count=count)
                flow_controls.compare_rows(info, goals, changes)
                if kamotsu is not None:
                    verify_release(kamotsu, altered, goals, sources=(candidate, spec), open_ids=(name,))
                text += f"\nnamespace {edit}\n" + evidence(altered, goals)
                text += rejection(case, goals, row, name, values) + f"\nend {edit}\n"
        text += f"\nend {case}\n\nend Makoto.S1.Bridge.EdgeCases\n"
        (directory / f"Extended{case}.lean").write_bytes(text.encode("utf-8"))
