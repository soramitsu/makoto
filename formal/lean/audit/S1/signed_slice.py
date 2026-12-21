"""Replay signed arithmetic, checked slice conversions and byte writeback."""

import json

import flow_controls
import projection_terms


B = 1 << 63
MIXED = (18, 7, 7, (6, 10), (-1, 2), (-3, 2), (1, 4))
CANCEL = (2, 0, 0, (B-1, B-1), (1, 1), (1-B, 1-B), (1, 2))
BELOW = (5, 255, 255, (-8, -7), (-2, -2), (-5, -4), (1, 2))
# False row positions are one-based. Each tuple gives the four runtime
# inputs at that row, except for the helper's independent result check.
CASES = (
    ("Mixed", MIXED, "7016239f23ba18fe2a2b542ff869059ff77e4615bd04d7e64c63bd2143595443", (
        ("Negative", (*MIXED[:3], (5, 10), *MIXED[4:]),
         {4: (5, 2, -3, 1), 8: (5, 2, -3, 1)}),
        ("Empty", (*MIXED[:-1], (0, 4)), {12: (6, 0, 0, 0)}),
        ("Long", (*MIXED[:-1], (1, 5)), {11: (10, 2, 2, 5)}))),
    ("Cancel", CANCEL, "1155b6514da04abfbc0ae14d756c30a6d76c07be637b23c4e5c8a91f32f1a6c7", (
        ("Product", (*CANCEL[:4], (2, 2), (B//2, B//2), (1, 2)),
         {4: (B-1, 2, B//2, 1), 5: (B-1, 2, B//2, 1)}),
        ("Lower", (*CANCEL[:5], (1, 1), (1, 2)),
         {4: (B-1, 1, 1, 1), 6: (B-1, 1, 1, 1)}),
        ("Wrong", (2, 1, *CANCEL[2:]), {3: None}))),
    ("Below", BELOW, "45ab8e032a0b1bb6a0b36e7fe7ce25f3df4db7b7d55e775e113917d0ef4ca138", (
        ("Upper", (*BELOW[:-1], (B-1, B-1)),
         {7: (-7, -2, -4, B-1), 11: (-8, -2, -4, B-1)}),
        ("Reverse", (*BELOW[:-1], (-1, -1)),
         {9: (-8, -2, -4, -1), 10: (-7, -2, -4, -1)}))),
)

MODULES = ["ObservedSignedSlice" + case for case, *_ in CASES]
NAMES = [f"SignedSlice.Cases.{case}.{name}" for case, *_ in CASES
         for name in ("source", "matched", "valid", "correct")]
CONTROLS = [f"SignedSlice.Cases.{case}.{edit}.{name}" for case, _, _, edits in CASES
            for edit, _, failures in edits
            for name in ["rejected", *(f"false_row_{i}" for i in failures)]]
CONTROLS.append("SignedSlice.Cases.Mixed.decode_controls")

HEADER = """import SignedSliceRelease
namespace Makoto.S1.SignedSlice.Cases
open Windows NativeProof.CoreJson Projection
set_option maxRecDepth 50000
set_option maxHeartbeats 100000000
"""


def evidence(raw, info, args):
    from production import tree

    n, v, o, *domains = args
    bounds = ", ".join(f"⟨{a},{b}⟩" for a, b in domains)
    return f"""
private def witness : J := {tree(json.loads(raw))}
def bytes : CoreBytes.Bytes := ({len(raw)}, 0x{raw[::-1].hex()})
def model : SignedSlice.Shape := ⟨{n},{v},{o},{bounds}⟩
def observed : Inventory := {projection_terms.inventory(info, signed=True)}

private theorem encoded : CoreBytes.encode 64 witness = some bytes := by decide +kernel
private theorem parsed : SignedSlice.decode witness = some model := by core_refl
theorem source : CoreBytes.Projected bytes SignedSlice.decode model := ⟨64,witness,encoded,parsed⟩
theorem matched : SignedSlice.Matches model observed := ⟨by core_refl, by decide +kernel⟩
"""


def source(args):
    n, v, o, start, step, delta, width = args
    return f"""fn put(p: &mut [u8])
    requires p.len() > 0
    ensures p[0] == {o}
{{
    p[0] = {v};
}}

fn fill(p: &mut [u8; {n}], start: i64, step: i64, delta: i64, width: i64)
    requires {start[0]} <= start
    requires start <= {start[1]}
    requires {step[0]} <= step
    requires step <= {step[1]}
    requires {delta[0]} <= delta
    requires delta <= {delta[1]}
    requires {width[0]} <= width
    requires width <= {width[1]}
    ensures p.len() == {n}
    ensures p[start as int + step as int * delta as int] == {o}
{{
    let offset = step * delta;
    let lo = start + offset;
    let hi = lo + width;
    let a = lo as usize;
    let b = hi as usize;
    put(&mut p[a..b]);
}}

fn main() {{}}
""".encode()


ACCEPT = """
theorem valid : Valid observed.rows :=
  checked source matched (by decide +kernel)

theorem correct : ∀ q, CoreBytes.Projected bytes SignedSlice.decode q → q.Correct :=
  SignedSlice.released source matched valid
"""


def decode_controls(raw):
    from production import tree

    wrapped = json.loads(raw)
    wrapped["fns"][6]["body"][3]["kind"]["Let"]["rv"]["Cast"]["wrapping"] = True
    stale = json.loads(raw)
    arg = stale["fns"][6]["body"][6]["kind"]["Call"]["args"][0]
    arg["Mut"]["proj"][0]["Range"][0] = 8
    return f"""
private def wrapping : J := {tree(wrapped)}
private def stale : J := {tree(stale)}
theorem decode_controls :
    SignedSlice.decode wrapping = none ∧ SignedSlice.decode stale = none ∧
    observed.checked = false :=
  ⟨by core_refl,by core_refl,by decide +kernel⟩
"""


def counterexample(info, args, i, probe):
    g = info["goals"][i-1]
    if probe is None:
        env = "{ lists := fun j => if j = 2 then [1] else [0] }"
    else:
        x, a, b, w = probe
        env = f"probe {args[0]} ({x}) ({a}) ({b}) ({w})"
    return f"""
private def row{i} : Row := {projection_terms.row(g, signed=True)}
private def env{i} : Env := {env}

theorem false_row_{i} :
    observed.rows[{i-1}]? = some row{i} ∧ row{i}.id = "{g['id']}" ∧ ¬ row{i}.valid := by
  refine ⟨rfl,rfl,?_⟩
  intro ok
  refine (show ¬ row{i}.claim.eval env{i} 0 from ?_) (ok env{i} ?_)
  · simp only [row{i},E.eval]
    decide +kernel
  · simp only [row{i},holds_cons,holds_nil,E.eval]
    repeat' first
      | apply And.intro
      | exact zero_bytes {args[0]}
      | exact zero_bytes 1
      | exact singleton_byte (x := 1) (by simp [Word])
      | decide +kernel
"""


def rejection(case, goals, args, failures):
    rows = "".join(counterexample(goals, args, i, p) for i, p in failures.items())
    first = next(iter(failures))
    return rows + f"""
theorem rejected :
    ¬ model.Safe ∧ bytes ≠ {case}.bytes ∧ observed.rows ≠ {case}.observed.rows ∧
      ¬ SignedSlice.Matches model {case}.observed :=
  SignedSlice.refused {case}.source {case}.matched {case}.valid source matched (fun h =>
    false_row_{first}.2.2 (h _ (List.mem_of_getElem? false_row_{first}.1)))
"""


def generate(directory, exe, work, controls, kamotsu):
    from production import HERE, observe, verify_release

    spec = (HERE / "flow/main.spec.mkt").read_bytes()
    for case, args, digest, edits in CASES:
        src = source(args)
        raw, info = observe(exe, work, src, spec, aggregate=True, flow_count=14)
        if info["core"] != "sha256:" + digest:
            raise ValueError(f"unexpected signed slice Core for {case}")
        if kamotsu is not None:
            verify_release(kamotsu, raw, info, sources=(src, spec))
        text = HEADER + f"\nnamespace {case}\n" + evidence(raw, info, args) + ACCEPT
        if controls:
            if case == "Mixed":
                text += decode_controls(raw)
            for edit, shape, failures in edits:
                altered = source(shape)
                changed, goals = observe(exe, work, altered, spec, aggregate=True, flow_count=14)
                flow_controls.compare_rows(info, goals, [3] if edit == "Wrong" else list(range(4, 15)))
                ids = tuple(goals["goals"][i-1]["id"] for i in failures)
                if kamotsu is not None:
                    verify_release(kamotsu, changed, goals, sources=(altered, spec), open_ids=ids)
                text += f"\nnamespace {edit}\n" + evidence(changed, goals, shape)
                text += rejection(case, goals, shape, failures) + f"end {edit}\n"
        text += f"\nend {case}\nend Makoto.S1.SignedSlice.Cases\n"
        (directory / f"ObservedSignedSlice{case}.lean").write_text(text, encoding="utf-8")
