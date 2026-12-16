"""Extract the complete-goal root assembly from native_proof/lower.rs."""

import argparse
import hashlib
from pathlib import Path

from source_mutations import check_mutations

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parents[3] / "crates/kamotsu/src/native_proof/lower.rs"
OUT = HERE / "TranslateRootsSource.lean"
DECISIONS = (
    ("ctx.term(&goal.claim, 0)?.prop()?", "ctx.term(&goal.claim, 0).and_then(Value::prop).unwrap_or(0)", "wholeClaim"),
    ("Ok(id) => pending.push((id, true))", "Ok(id) => pending.push((id, false))", "hypPositive"),
    ("Err(msg) => return Err(msg)", "Err(_msg) => continue", "rejectFailure"),
    ("pending.reverse();", "/* preserve forward order */", "reverseHyps"),
    ("map(|&id| (id, true))", "map(|&id| (id, false))", "lengthPositive"),
    ("pending.push((claim, false));", "pending.push((claim, true));", "claimNegative"),
    ("pending.push((claim, false));", "/* omit the conclusion root */", "includeClaim"),
    ("expand_with_cuts(&ctx.formulas, pending, cuts)?",
     "expand_with_cuts(&ctx.formulas, pending, cuts).unwrap_or_default()", "rejectExpansionFailure"),
)


def source():
    text = SOURCE.read_text()
    start = text.index("fn translate(goal:")
    end = text.index("\n#[cfg(test)]\nmod tests", start)
    variable = text[text.index("    fn variable("):text.index("    fn visit(")]
    errors = text[text.index("enum LowerError {"):text.index("const MAX_BINDERS:")]
    prop = text[text.index("    fn prop(self)"):text.index("    fn has_carrier(")]
    hypothesis = text[text.index("    fn hypothesis("):text.index("    fn term(")]
    return errors + prop + variable + hypothesis + text[start:end]


def extract(text):
    # The two conclusion mutations share the same production statement.
    flags = {key: True for _, _, key in DECISIONS}
    shape = text
    for old, changed, key in DECISIONS:
        if changed in shape:
            if shape.count(changed) != 1:
                raise ValueError(f"ambiguous change to {key}")
            flags[key] = False
            shape = shape.replace(changed, old)
    if hashlib.sha256(shape.encode()).hexdigest() != DIGEST:
        raise ValueError("review the changed root assembly, column allocation or terminal projection")
    for old, _, key in DECISIONS:
        if shape.count(old) != 1:
            raise ValueError(f"unexpected {key} source location")
    return "\n".join(["-- Extracted by translate_roots.py from native error classification, hypothesis lowering and translate.",
                      "namespace NativeProof.TranslateRootsSource",
                      *[f"def {k} : Bool := {str(v).lower()}" for k,v in flags.items()],
                      "end NativeProof.TranslateRootsSource", ""])


DIGEST = "61f329dc94198cf4b61dfc7bd5495be658a844d74fb2b264d307815458f068fe"

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--mutations", action="store_true")
    options = parser.parse_args()
    production = source()
    lean = extract(production)
    if options.write:
        OUT.write_text(lean)
    elif OUT.read_text() != lean:
        raise ValueError("stale lowering root model")
    if options.mutations:
        check_mutations(production, extract, OUT.name, ["TranslateRootsSource", "TranslateRoots"],
                        [(old, new, "TranslateRoots") for old,new,_ in DECISIONS])
