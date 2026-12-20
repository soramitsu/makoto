"""Lift Ukehi's draft collection and its projection into the printed goal inventory."""

import argparse
import hashlib
from pathlib import Path

from source_mutations import check_mutations

HERE = Path(__file__).resolve().parent
UKEHI = HERE.parents[3] / "crates/ukehi/src"
OUTPUT = HERE / "GoalInventorySource.lean"

# Include the rules gate and checked cases before collection, and the
# separate function that chooses symbolic or concrete model application.
# These source pins supplement the theorem about already collected drafts.
ENUM_DIGEST = "860307d5b10a032a4a84efd1a54baf702a163f98e4e077ae94a6dacb3adf2911"
FUNCTION_DIGEST = "c43508c69da265bbc7e8207f487c39ab110b0595e8056658e45951e548e97155"
# The modular emitter sets closed_test_rules to false. The hypotheses
# hashed here include symbolic model facts before any proof-specific erasure.
EMIT_DIGEST = "a3b4fddb3201bc233b1ef9179a4fd2b90100ed8b74ac2eb95fb1f18418680ee2"
ENUM_START = "pub(crate) fn enumerate_validated_with("
FUNCTION_START = "fn function(p: &Program, id: FnId,"
EMIT_START = "    let render = |start: usize, chunk: &[Obligation]|"
ITEM = "for it in items {"
DRAFT = "for d in drafts {"
DUPLICATE = "if !seen.insert(id.clone())"
OBLIGATION = "let obligations = obs.list.as_slice();"
BINDER = "g.binders.iter().map(|b| (&b.bv, &b.carrier))"
HYPOTHESIS = "g.hyps.iter().map(|h| &h.term)"
CHOICES = [
    (ITEM, "for it in items.into_iter().take(1) {", "items"),
    (DRAFT, "for d in drafts.into_iter().take(1) {", "drafts"),
    (DUPLICATE, "if !seen.insert(id.clone()) && false", "unique"),
    (OBLIGATION, "let obligations = &obs.list[..obs.len().min(1)];", "obligations"),
    (BINDER, "g.binders.iter().take(1).map(|b| (&b.bv, &b.carrier))", "allBinders"),
    (HYPOTHESIS, "g.hyps.iter().take(1).map(|h| &h.term)", "hypotheses"),
]
ROUTING_CONTROLS = [
    ("if rules != Rules::V2 {", "if false {"),
    ("Some(makoto_interp::CheckedCases::check(p)", "Some(unchecked(p)"),
    ("if f.intrinsic.is_some() {", "if f.intrinsic.is_some() || f.test {"),
    ("function(p, id, f, cases.as_ref())?", "function(p, id, f, None)?"),
    ("if cases.is_some() && !f.test {", "if cases.is_some() {"),
    ("ex.enable_models();", ""),
    ("crate::contract_cases::strengthen(&mut ex, id, cases)?;", ""),
    ("drafts.extend(ex.drafts);", ""),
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
    function = section(source, FUNCTION_START, "\n/// An example")
    # The parallel printer splits this slice contiguously, numbers each chunk by its
    # start offset and joins in slice order. Pin scheduling and render_goal together.
    emit = section(source, EMIT_START, "\nfn globals(")
    for actual, digest in [(enum, ENUM_DIGEST), (function, FUNCTION_DIGEST), (emit, EMIT_DIGEST)]:
        if hashlib.sha256(actual.encode()).hexdigest() != digest:
            raise ValueError("unrecognized Ukehi inventory source; review the changed Rust code")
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
        sections = [section(src, ENUM_START, "\n// ---"), section(src, FUNCTION_START, "\n/// An example")]
        for old, new in ROUTING_CONTROLS:
            if sum(part.count(old) for part in sections) != 1:
                raise ValueError(f"ambiguous inventory control: {old}")
            target = next(part for part in sections if old in part)
            try:
                extract(src.replace(target, target.replace(old, new)))
            except ValueError as error:
                if "unrecognized Ukehi inventory source" not in str(error):
                    raise
            else:
                raise ValueError(f"accepted inventory change: {old}")
        print(f"Rejected {len(ROUTING_CONTROLS)} changes to item collection and model dispatch.", flush=True)
        cases = [(old, new, "GoalInventory") for old, new, _ in CHOICES]
        check_mutations(src, extract, OUTPUT.name, ["GoalInventorySource", "GoalInventory"], cases)


if __name__ == "__main__":
    main()
