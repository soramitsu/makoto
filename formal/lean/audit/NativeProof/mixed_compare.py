"""Extract the signed-row direction and final negation of each native comparison."""
import argparse
import re
from pathlib import Path

from source_mutations import check_mutations

HERE = Path(__file__).resolve().parent
LOWER = HERE.parents[3] / "crates/kamotsu/src/native_proof/lower.rs"
OUT = HERE / "MixedCompareSource.lean"
KINDS = ("Le", "Gt", "Ge", "Lt", "Eq", "Ne")
ORDER_ARM = re.compile(r"Op::(\w+) \| Op::(\w+) => \{ let ge = self\.nonnegative\(combine\(([ab]), "
                       r"&([ab]), i128::checked_sub\)\?\); Ok\(Value::Prop\(if op == Op::(\w+) "
                       r"\{ self\.insert\(Formula::Not\(ge\)\) \} else \{ ge \}\)\) \}")
EQUAL_ARM = re.compile(r"Op::Eq \| Op::Ne => \{ let diff = combine\(a, &b, i128::checked_sub\)\?; "
                       r"let neg = scale\(diff\.clone\(\), -1\)\?; let ge = self\.nonnegative\(diff\); "
                       r"let le = self\.nonnegative\(neg\); let eq = self\.insert\(Formula::And\(ge, le\)\); "
                       r"Ok\(Value::Prop\(if op == Op::(Eq|Ne) \{ self\.insert\(Formula::Not\(eq\)\) "
                       r"\} else \{ eq \}\)\) \}")
MUTATIONS = [
    ("combine(b, &a", "combine(a, &b", "MixedCompare"),
    ("if op == Op::Gt", "if op == Op::Le", "MixedCompare"),
    ("if op == Op::Lt", "if op == Op::Ge", "MixedCompare"),
    ("if op == Op::Ne", "if op == Op::Eq", "MixedCompare"),
]


def extract(text):
    rest = " ".join(text.split())
    arms = {}
    for _ in range(2):
        m = ORDER_ARM.match(rest)
        if not m:
            raise ValueError("unrecognized Rust order comparison arm")
        p, q, left, right, neg = m.groups()
        if left == right or p == q or neg not in (p, q) or p in arms or q in arms:
            raise ValueError("unsupported Rust order comparison operation")
        base = "forward" if left == "a" else "reverse"
        arms.update({k: (base, k == neg) for k in (p, q)})
        rest = rest[m.end():].lstrip()
    m = EQUAL_ARM.fullmatch(rest)
    if not m or set(arms) != set(KINDS[:4]):
        raise ValueError("unrecognized native signed comparison dispatch")
    for k in ("Eq", "Ne"):
        arms[k] = ("equal", k == m[1])
    lines = ["-- Extracted from Lowering::int_binary by mixed_compare.py.",
             "namespace NativeProof.MixedCompare", "",
             "inductive Op where | le | gt | ge | lt | eq | ne deriving DecidableEq",
             "inductive Base where | forward | reverse | equal deriving DecidableEq",
             "def plan : Op → Base × Bool"]
    lines.extend(f"  | .{k.lower()} => (.{arms[k][0]}, {str(arms[k][1]).lower()})" for k in KINDS)
    return "\n".join([*lines, "", "end NativeProof.MixedCompare", ""])


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--write", action="store_true")
    cli.add_argument("--mutations", action="store_true")
    cli.add_argument("--cases", action="store_true")
    args = cli.parse_args()
    rust = LOWER.read_text()
    start = rust.index("Op::Le | Op::Gt =>", rust.index("fn int_binary("))
    source = rust[start:rust.index("Op::Mul => unsupported(", start)]
    parsed = extract(source)
    if args.write:
        OUT.write_text(parsed)
    elif parsed != OUT.read_text():
        raise ValueError("stale native comparison dispatch model")
    if args.cases:
        from mixed_compare_cases import run
        run()
    if args.mutations:
        check_mutations(source, extract, OUT.name, ["MixedCompareSource", "MixedCompare"], MUTATIONS)


if __name__ == "__main__":
    main()
