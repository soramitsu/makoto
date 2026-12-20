"""Lift Ukehi's raw recursive codec and wrapper recognizers."""
import argparse
import re
from pathlib import Path

from radix_rules import Builder, compact, digest
from source_mutations import check_mutations

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3] / "crates/ukehi/src"
SOURCE = ROOT / "footprint/prefix.rs"
OUTPUT = HERE / "RadixCodecSource.lean"


def wrapper_forms(s):
    header = s.index("    pub fn encoded_prefix_ranges")
    finish = s.index("// Normalize just", header)
    code = s[header:finish]
    ops = re.findall(r"let \([^;=]+\) = bin\([^;]*?, Op::(\w+)\)\?;", code)
    if len(ops) != 11:
        raise ValueError(f"unexpected wrapper checks: {ops}")
    outer, arms, yes_if, no_if, yes_and, yes_eq, yes_add, no_and, no_eq, no_add, read_eq = ops
    def op(o, a, b):
        token = {"And": "∧", "Or": "∨", "Imp": "→", "Eq": "=", "Ne": "≠",
                 "Lt": "<", "Le": "≤", "Add": "+", "Sub": "-"}[o]
        return f"({a} {token} {b})"
    variable = op(yes_and, op(yes_eq, "end_", op(yes_add, "at_", "width")), "digit")
    fixed = op(no_and, op(no_eq, "end_", op(no_add, "at_", "count")), op(read_eq, "read", "value"))
    expression = op(outer, "common", op(arms, op(yes_if, "(mode=true)", variable),
                                        op(no_if, "(¬mode=true)", fixed)))
    masked = re.sub(r"(let \([^;=]+\) = bin\([^;]*?, Op::)\w+(\)\?;)", r"\1__JOIN__\2", code)
    return expression, s[:header] + masked + s[finish:]


def extract(s):
    # Match the branching code, return polarities, default arms and type
    # checks completely. Interpret the syntactic expressions compared by Rust.
    wrapper, s = wrapper_forms(s)
    alias = re.search(r"aliases\.push\(\(b\.id, (v|crate::term::int\(0\))\)\);", s)
    branches = re.search(r"Some\(crate::term::and\(\s*re\(([ca]), aliases, fuel\)\?,\s*re\(([ca]), aliases, fuel\)\?,\s*\)\)", s)
    fuel = re.search(r"range_check\(bounds, &ids, &mut Vec::new\(\), &mut (\d+)\)\?", s)
    if not all((alias, branches, fuel)):
        raise ValueError("unsupported lexical range normalizer")
    alias_expr = "value" if alias[1] == "v" else "zero"
    left, right = ["condition" if sym == "c" else "branch" for sym in branches.groups()]
    cursor_fuel = fuel[1]
    # The remaining lexical checks, scope push/pop and unsupported cases stay pinned.
    s = (s.replace(alias[0],"__ALIAS__").replace(branches[0],"__AND__").replace(fuel[0],"__RANGE__"))
    actual = s[s.index("    pub fn radix_codec_radix"):s.index("    /// Return the actual compact-codec")]
    captures = {
        "small": r"bin\(test, Op::(\w+)\)\?",
        "min": r"if r < (\d+) \|\|",
        "last": r"\*base != (eq\(seq_get\(s.clone\(\), at.clone\(\)\), v.clone\(\)\))",
        "more": r"\|\| \*digit\s*!= (eq\([\s\S]*?\n\s*\))\n\s*\{",
        "child": r"&& args == \[(s, [^\]]+)\]",
    }
    parts = {}
    for key, pattern in captures.items():
        match = re.search(pattern, actual)
        if not match:
            raise ValueError(f"missing codec expression {key}")
        parts[key] = match[1]
        a, b = match.span(1)
        actual = actual[:a] + f"__{key}__" + actual[b:]
    rest = s[:s.index("    pub fn radix_codec_radix")] + s[s.index("    /// Return the actual compact-codec"):]
    if digest(actual + rest) != FINGERPRINT:
        raise ValueError(f"Ukehi codec/guard/wrapper matcher changed: {digest(actual + rest)}")
    fp = (ROOT / "footprint.rs").read_text()
    # element_range accepts only the length-of-subject guard. Include
    # the shared guard parser and its rejection of mismatched subjects.
    helpers = fp[fp.index("fn integer("):fp.index("\n}",fp.index("pub(crate) fn element_guard("))+2]
    if digest(helpers) != RANGE: raise ValueError("Ukehi interval/domain helper changed")
    b = Builder(["s", "at_", "v", "r"])
    def convert(expr):
        expr = re.sub(r"\bat\b", "at_", expr)
        expr = expr.replace("int(r)","r").replace("int(1)","one").replace("infix(","bin(")
        return b.expr(expr)
    small = parts["small"].lower()
    base, marked = convert(parts["last"]), convert(parts["more"])
    child = convert("call(vec!["+parts["child"]+"])")
    alias_arg = "_zero value" if alias_expr == "value" else "zero _value"
    join_args = " ".join(var if var in (left, right) else "_"+var
                         for var in ("condition", "branch"))
    return "\n".join(["/- Generated from the raw Ukehi codec matcher by radix_codec_rules.py. -/",
        "import audit.NativeProof.RadixSyntax", "namespace NativeProof.RadixSyntax","",
        f"def codecMinimum : Int := {parts['min']}", f"def cursorFuel : Nat := {cursor_fuel}",
        f"def rangeAlias ({alias_arg} : α) : α := {alias_expr}",
        f"def rangeJoin (both : α → α → α) ({join_args} : α) : α := both {left} {right}",
        "def codecYes (f : Head) (s at_ v r : E) : E :=",
        f"  .ite (.bin .{small} v r) {base} (.ite {marked} {child} .no)","",
        "def wrapperBody (common digit : Prop) (mode : Bool)",
        "    (at_ end_ width count read value : Int) : Prop :=", f"  {wrapper}", "",
        "end NativeProof.RadixSyntax",""])


FINGERPRINT = "a1af6714c86c319fd7904561dd901d0afe00b2260c3c6eafc9072c826a09e129"
RANGE = "dce721f767311e93ddb4d14ba215b5d9af65ba42eefe834851ff6cf8109611f5"


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write", action="store_true")
    p.add_argument("--mutations", action="store_true")
    opts = p.parse_args()
    src = SOURCE.read_text()
    result = extract(src)
    if opts.write: OUTPUT.write_text(result)
    elif result != OUTPUT.read_text(): raise SystemExit("raw Ukehi codec syntax is stale")
    if opts.mutations:
        check_mutations(src, extract, OUTPUT.name, ["RadixCodecSource", "RadixRangeWalk", "RadixCodec"], [
            ("infix(Op::Add, int(r), infix(Op::Mod, v.clone(), int(r)))",
             "infix(Op::Sub, int(r), infix(Op::Mod, v.clone(), int(r)))", "RadixCodec"),
            ("s, infix(Op::Add, at, int(1)), infix(Op::Div, v, int(r))",
             "s, infix(Op::Add, at, int(1)), infix(Op::Mod, v, int(r))", "RadixCodec"),
            ("aliases.push((b.id, v))", "aliases.push((b.id, crate::term::int(0)))", "RadixRangeWalk"),
            ("bin(variable, Op::Imp)", "bin(variable, Op::Or)", "RadixCodec"),
        ])


if __name__ == "__main__":
    main()
