"""Lift Ukehi's draft collection and its projection into the printed goal inventory."""

import argparse
import hashlib
from pathlib import Path

from source_mutations import check_mutations

HERE = Path(__file__).resolve().parent
UKEHI = HERE.parents[3] / "crates/ukehi/src"
OUTPUT = HERE / "GoalInventorySource.lean"

# The remainder of each Rust loop is reviewed as a whole. In particular an
# extra filter, early return or a change to the copied goal cannot go unnoticed.
ENUM_DIGEST = "0b3b829c6b45a65cf8bc36347e0147efb65a0e69f1a00be5742f36c6a631142a"
EMIT_DIGEST = "ba58b28acc71ac41f2bd19ef883e328ec3b185138edc8d13220b809d36ef3e9f"
ENUM_START = "    let (ledger, deps) = ledger(p)?;"
EMIT_START = "    let render = |start: usize, chunk: &[Obligation]|"
ITEM = "for it in items {"
DRAFT = "for d in drafts {"
DUPLICATE = "if !seen.insert(id.clone())"
OBLIGATION = "let obligations = obs.list.as_slice();"
HYPOTHESIS = "g.hyps.iter().map(|h| &h.term)"
CHOICES = [
    (ITEM, "for it in items.into_iter().take(1) {", "items"),
    (DRAFT, "for d in drafts.into_iter().take(1) {", "drafts"),
    (DUPLICATE, "if !seen.insert(id.clone()) && false", "unique"),
    (OBLIGATION, "let obligations = &obs.list[..obs.len().min(1)];", "obligations"),
    (HYPOTHESIS, "g.hyps.iter().take(1).map(|h| &h.term)", "hypotheses"),
]


def section(source, start, end):
    if source.count(start) != 1:
        raise ValueError(f"expected one inventory section beginning {start}")
    return start + source.split(start)[1].split(end, 1)[0]


def extract(source):
    # Read the actual collection and emission choices first, reconstruct the
    # common source skeleton, then require an exact match to the audited code.
    settings = {}
    for original, alternative, field in CHOICES:
        if alternative in source:
            source = source.replace(alternative, original, 1)
            settings[field] = False
        else:
            settings[field] = True
    enum = section(source, ENUM_START, "\n// ---")
    # The parallel printer splits this slice contiguously, numbers each chunk by its
    # start offset and joins in slice order. Pin scheduling and render_goal together.
    emit = section(source, EMIT_START, "\nfn globals(")
    for actual, digest in [(enum, ENUM_DIGEST), (emit, EMIT_DIGEST)]:
        if hashlib.sha256(actual.encode()).hexdigest() != digest:
            raise ValueError("unrecognized Ukehi inventory loop; review the changed Rust code")
    result = ["-- Generated from enumerate.rs and emit.rs by goal_inventory.py.",
              "namespace NativeProof.GoalInventory", ""]
    for field, full in settings.items():
        if field == "unique":
            result.append(f"def requireUnique : Bool := {str(full).lower()}")
        else:
            result.append(f"def {field} (xs : List α) := " + ("xs" if full else "xs.take 1"))
    result += ["", "end NativeProof.GoalInventory", ""]
    return "\n".join(result)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--mutations", action="store_true")
    args = parser.parse_args()
    src = "\n".join((UKEHI / filename).read_text() for filename in ["enumerate.rs", "emit.rs"])
    result = extract(src)
    if args.write:
        OUTPUT.write_text(result)
    elif result != OUTPUT.read_text():
        raise ValueError("goal inventory source differs; rerun with --write and review")
    if args.mutations:
        cases = [(old, new, "GoalInventory") for old, new, _ in CHOICES]
        check_mutations(src, extract, OUTPUT.name, ["GoalInventorySource", "GoalInventory"], cases)


if __name__ == "__main__":
    main()
