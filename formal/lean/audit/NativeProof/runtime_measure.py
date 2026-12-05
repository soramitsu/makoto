"""Read the big-integer termination checks in the reference interpreter."""
import argparse
import re
from pathlib import Path
from source_mutations import check_mutations

HERE = Path(__file__).resolve().parent
INPUT = HERE.parents[3] / "crates/makoto-interp/src/exec.rs"
OUTPUT = HERE / "RuntimeMeasureSource.lean"
LOOP = "(Some(Ok(old)), Ok(new)) => Ok(descends(old, new))"
CALL = "Some(Ok(old)) => Ok(descends(old, &new))"


def extract(source):
    match = re.search(
        r"fn descends\(old: &\[BigInt\], new: &\[BigInt\]\) -> bool \{\s*"
        r"for \(o, n\) in old.iter\(\).zip\(new\) \{\s*if n (!=|==) o \{\s*"
        r"return n (<|>) o && (!?)o.is_negative\(\);\s*\}\s*\}\s*(true|false)\s*\}", source)
    if not match:
        raise ValueError("unknown interpreter termination decision")
    different, cmp, neg, empty = match.groups()
    wrappers = []
    for name, site, reversed_site in [
        ("loop", LOOP, LOOP.replace("old, new", "new, old")),
        ("call", CALL, CALL.replace("old, &new", "&new, old")),
    ]:
        if source.count(site) + source.count(reversed_site) != 1:
            raise ValueError(f"unknown {name} termination arguments")
        args = "old new" if site in source else "new old"
        wrappers.append(f"def {name}Check (old new : List Int) := walk {args}")
    result = f"""-- Generated from the reference interpreter's descends and both call sites.
namespace NativeProof.RuntimeMeasure

def walk : List Int → List Int → Bool
  | o :: os, n :: ns =>
    if n {'≠' if different == '!=' else '='} o then decide (n {cmp} o ∧ {'0 ≤ o' if neg else 'o < 0'})
    else walk os ns
  | _, _ => {empty}

"""
    return result + "\n".join(wrappers) + "\n\nend NativeProof.RuntimeMeasure\n"


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--write", action="store_true")
    cli.add_argument("--mutations", action="store_true")
    opts = cli.parse_args()
    s = INPUT.read_text()
    result = extract(s)
    if opts.write:
        OUTPUT.write_text(result)
    elif result != OUTPUT.read_text():
        raise ValueError("runtime measure model differs from interpreter")
    if opts.mutations:
        cases = [
            ("if n != o {\n            return n < o", "if n == o {\n            return n < o"),
            ("return n < o && !o.is_negative()", "return n > o && !o.is_negative()"),
            ("return n < o && !o.is_negative()", "return n < o && o.is_negative()"),
            ("false\n}\n\n/// Whether a type is an aggregate", "true\n}\n\n/// Whether a type is an aggregate"),
            (LOOP, LOOP.replace("old, new", "new, old")), (CALL, CALL.replace("old, &new", "&new, old")),
        ]
        check_mutations(s, extract, OUTPUT.name, ["RuntimeMeasureSource", "RuntimeMeasure"],
                        [(a, b, "RuntimeMeasure") for a, b in cases])


if __name__ == "__main__":
    main()
