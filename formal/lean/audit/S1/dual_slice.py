"""Independent checked signed products and sums for both endpoints of a slice."""

import json

import flow_controls
import projection_terms
from chain_cases import evidence, header
from chain_print import Quoter


PARAMETERS = ("start", "step", "delta", "finish", "stride", "shift")
MIXED = (27, 7, 7, (6, 10), (-1, 2), (-3, 2), (19, 21), (-2, 1), (-3, 2))
B = 1 << 63
CANCEL = (2, 255, 255, (B-1, B-1), (1, 1), (1-B, 1-B), (3-B, 3-B), (1, 1), (B-1, B-1))


ENDPOINTS = """    let offset = step * delta;
    let lo = start + offset;
    let span = stride * shift;
    let hi = finish + span;
    let a = lo as usize;
    let b = hi as usize;"""


def requires(domains):
    return "\n".join(f"    requires {lo} <= {p}\n    requires {p} <= {hi}"
                     for p, (lo, hi) in zip(PARAMETERS, domains, strict=True))


def source(args):
    n, v, o, *domains = args
    params = ", ".join(p + ": i64" for p in PARAMETERS)
    return f"""fn put(p: &mut [u8])
    requires p.len() > 0
    ensures p[0] == {o}
{{
    p[0] = {v};
}}

fn fill(p: &mut [u8; {n}], {params})
{requires(domains)}
    ensures p.len() == {n}
    ensures p[start as int + step as int * delta as int] == {o}
{{
{ENDPOINTS}
    put(&mut p[a..b]);
}}

fn main() {{}}
""".encode()


# Rows are one-based in the exact inventory. The second product can
# overflow even when the mathematical upper endpoint is the legal value 2.
CASES = (
    ("Mixed", MIXED, "2784deb1c853399647d80a8f914e92281db90edb8473c196fcdaa1b0e1ebd3c0", (
        ("Negative", (*MIXED[:3], (5, 10), *MIXED[4:]),
         {4: (5, 2, -3, 19, 0, 0), 9: (5, 2, -3, 19, 0, 0)}),
        ("Reversed", (*MIXED[:6], (17, 21), *MIXED[7:]),
         {11: (10, 2, 2, 17, -2, 2), 13: (10, 2, 2, 18, -2, 2)}),
        ("Excess", (*MIXED[:6], (19, 22), *MIXED[7:]),
         {12: (10, 2, 2, 22, -2, -3)}))),
    ("Cancel", CANCEL, "976e86aa555aff564dfd2946c63b6c6bbe1dc9e09313519eb546055285115c45", (
        ("Product", (*CANCEL[:6], (2-B, 2-B), (2, 2), (B//2, B//2)),
         {7: (B-1, 1, 1-B, 2-B, 2, B//2)}),
        ("Sum", (*CANCEL[:6], (1, 1), *CANCEL[7:]),
         {8: (B-1, 1, 1-B, 1, 1, B-1)}),
        ("Below", (*CANCEL[:8], (B-4, B-4)),
         {10: (B-1, 1, 1-B, 3-B, 1, B-4)}),
        ("Wrong", (2, 1, *CANCEL[2:]), {3: None}))),
)

MODULES = ["ObservedDualSlice" + case for case, *_ in CASES]
NAMES = [f"DualSlice.Cases.{case}.{name}" for case, *_ in CASES
         for name in ("source", "matched", "valid", "correct")]
CONTROLS = [f"DualSlice.Cases.{case}.{edit}.{name}" for case, _, _, edits in CASES
            for edit, _, failures in edits
            for name in ["rejected", *(f"false_row_{i}" for i in failures)]]
CONTROLS.append("DualSlice.Cases.Mixed.decode_controls")

ACCEPT = """
theorem valid : Valid observed.rows :=
  checked source matched (by decide +kernel)

theorem correct : ∀ q, CoreBytes.Projected bytes DualSlice.decode q → q.Correct :=
  DualSlice.released source matched valid
"""


def shape(args):
    n, v, o, *domains = args
    bounds = ", ".join(f"⟨{a},{b}⟩" for a, b in domains)
    return f"⟨{n},{v},{o},{bounds}⟩"


def decode_controls(raw):
    from production import tree

    def body(program, site):
        return program["fns"][6]["body"][site]["kind"]

    swapped, reused, wrapping, stale, wrong_bound = [json.loads(raw) for _ in range(5)]
    product = body(swapped, 2)["Let"]["rv"]["Binary"]
    product["lhs"], product["rhs"] = product["rhs"], product["lhs"]
    body(reused, 3)["Let"]["rv"]["Binary"]["rhs"]["Copy"] = 7
    body(wrapping, 5)["Let"]["rv"]["Cast"]["wrapping"] = True
    body(stale, 7)["Call"]["args"][0]["Mut"]["proj"][0]["Range"][1] = 12
    first_shift = wrong_bound["fns"][6]["requires"][-2]["prop"]["kind"]["Binary"][2]
    first_shift["kind"]["Lift"]["kind"]["Local"] = 3
    return f"""
private def swapped : J := {tree(swapped)}
private def reused : J := {tree(reused)}
private def wrapping : J := {tree(wrapping)}
private def stale : J := {tree(stale)}
private def wrongBound : J := {tree(wrong_bound)}

theorem decode_controls :
    DualSlice.decode swapped = none ∧ DualSlice.decode reused = none ∧
    DualSlice.decode wrapping = none ∧ DualSlice.decode stale = none ∧
    DualSlice.decode wrongBound = none :=
  ⟨by core_refl,by core_refl,by core_refl,by core_refl,by core_refl⟩
"""


def counterexample(info, n, i, probe):
    goal = info["goals"][i-1]
    if probe is None:
        env = "{ lists := fun j => if j = 2 then [1] else [0] }"
    else:
        env = f"DualSlice.probe {n} " + " ".join(f"({x})" for x in probe)
    return f"""
private def row{i} : Row := {projection_terms.row(goal, signed=True)}
private def env{i} : Env := {env}

theorem false_row_{i} :
    observed.rows[{i-1}]? = some row{i} ∧ row{i}.id = "{goal['id']}" ∧ ¬ row{i}.valid := by
  refine ⟨rfl,rfl,?_⟩
  intro ok
  refine (show ¬ row{i}.claim.eval env{i} 0 from ?_) (ok env{i} ?_)
  · simp only [row{i},E.eval]
    decide +kernel
  · simp only [row{i},holds_cons,holds_nil,E.eval]
    repeat' first
      | apply And.intro
      | exact zero_bytes {n}
      | exact zero_bytes 1
      | exact singleton_byte (x := 1) (by simp [Word])
      | decide +kernel
"""


def rejection(case, goals, n, failures):
    rows = "".join(counterexample(goals, n, i, p) for i, p in failures.items())
    first = next(iter(failures))
    return rows + f"""
theorem rejected :
    ¬ program.Safe ∧ bytes ≠ {case}.bytes ∧ observed.rows ≠ {case}.observed.rows ∧
      ¬ DualSlice.Matches program {case}.observed :=
  DualSlice.refused {case}.source {case}.matched {case}.valid source matched (fun h =>
    false_row_{first}.2.2 (h _ (List.mem_of_getElem? false_row_{first}.1)))
"""


def generate(directory, exe, work, controls, kamotsu):
    from production import HERE, observe, verify_release

    spec = (HERE / "flow/main.spec.mkt").read_bytes()
    for case, args, digest, edits in CASES:
        src = source(args)
        raw, info = observe(exe, work, src, spec, aggregate=True, flow_count=15)
        if info["core"] != "sha256:" + digest:
            raise ValueError(f"unexpected dual slice Core for {case}")
        if kamotsu is not None:
            verify_release(kamotsu, raw, info, sources=(src, spec))
        quoter = Quoter(signed=True)
        text = evidence(raw, info, shape(args), quoter, "DualSlice") + ACCEPT
        if controls:
            if case == "Mixed":
                text += decode_controls(raw)
            for edit, changed, failures in edits:
                altered = source(changed)
                core, goals = observe(exe, work, altered, spec, aggregate=True, flow_count=15)
                flow_controls.compare_rows(info, goals, [3] if edit == "Wrong" else list(range(4, 16)))
                if kamotsu is not None:
                    ids = tuple(goals["goals"][i-1]["id"] for i in failures)
                    verify_release(kamotsu, core, goals, sources=(altered, spec), open_ids=ids)
                text += f"\nnamespace {edit}\n" + evidence(core, goals, shape(changed), quoter, "DualSlice")
                text += rejection(case, goals, changed[0], failures) + f"end {edit}\n"
        text = (header("DualSlice", signed=True) + f"\nnamespace {case}\n" +
                quoter.declarations() + "\n" + text + f"\nend {case}\nend Makoto.S1.DualSlice.Cases\n")
        (directory / f"ObservedDualSlice{case}.lean").write_bytes(text.encode("utf-8"))
