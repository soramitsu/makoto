"""Check the rejected raw operands against their Lean rows before discarding process addresses."""
from retry_c import require


def sample(item):
    tag, _, tick, kind, p, width, q, before, after = item
    require(tag == "T", "expected a transfer")
    return [kind, tick, p, q, width, before, after]


def affected(group, tag, n):
    return [sample(r) if tag == "T" else r[2:] for r in group if r[:2] == [tag, n]]


def cases(rejections):
    require(len(rejections) == 18, "unexpected transfer control count")
    for record, good, changed in rejections[:13]:
        require(good is not None, "missing reference trace")
        item, = [b for a, b in zip(good, changed, strict=True) if a != b]
        tag, n = item[:2]
        require(tag in ("T", "F"), "unexpected change")
        yield record, tag, n, affected(good, tag, n), affected(changed, tag, n)

    # The mutant executions have their own process addresses. Repair
    # just the specified operands using the grant in the same run.
    for (record, good, changed), n in zip(rejections[13:], (10, 22, 23, 23, 23), strict=True):
        require(good is None, "expected a separate C execution")
        base = {owner: p for row in record["calls"] for tag, owner, p, _ in row if tag == "A"}
        bad = affected(changed, "T", n)
        fixed = [row.copy() for row in bad]
        if n == 10:
            fixed[0][2] = base[13]
        elif n == 22:
            fixed[1][2] = base[28] + 144
        else:
            fixed[1][2:] = [base[28] + 192, base[28] + 144, 0, [], []]
        require(fixed != bad, "ineffective C variant")
        yield record, "T", n, fixed, bad


HEADER = """import TransferTrace

namespace NativeProof.Rejections

def row (before : ArenaTrace.Groups) (events : List Arena.Event)
    (observed : List TransferRange.Sample) : Bool :=
  match Arena.run Arena.empty before.flatten, TransferPlan.plan[before.length]? with
  | some s, some ops => decide (TransferTrace.Row s events ops observed)
  | _, _ => false

def frees (events : List Arena.Event) (observed : List ReleaseSite.Sample) : Bool :=
  decide (ReleaseSite.gather events = observed)
"""


def generate(rejections, encode_events, encode_group):
    chunks = [HEADER]
    for i, (record, tag, n, fixed, changed) in enumerate(cases(rejections), 1):
        events = record["calls"] + record["cleanup"]
        fn = "frees"
        if tag == "T":
            fn = "row [" + ",\n".join(map(encode_events, events[:n-1])) + "]"
        args = fn + " " + encode_events(events[n-1])
        chunks.append(f"""
theorem case{i} :
    {args} {encode_group(fixed)} = true ∧
    {args} {encode_group(changed)} = false := by decide +kernel

run_cmd checkNativeProofAxioms ``case{i}
""")
    return "".join(chunks) + "\nend NativeProof.Rejections\n"
