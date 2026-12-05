"""Extract the accepted syntax of the four native recursive radix classifiers."""
import argparse
import hashlib
from pathlib import Path
import re

from source_mutations import check_mutations

HERE = Path(__file__).resolve().parent
NATIVE = HERE.parents[3] / "crates/kamotsu/src/native_proof"
OUTPUT = HERE / "RadixMatchSource.lean"
OPS = {op: op.lower() for op in ("Add", "Sub", "Mul", "Div", "Mod", "Ge", "Gt", "Le", "Lt", "Eq")}
TOKENS = re.compile(r"[A-Za-z_]\w*(?:::\w+)*|\d+|[()\[\],!&.]")
RANGE = re.compile(r"if !\((\d+)\.\.=([0-9]+)\)\.contains\(&base\)")


def compact(s):
    return re.sub(r"\s+", "", re.sub(r"//[^\n]*", "", s))


def digest(s):
    return hashlib.sha256(compact(s).encode()).hexdigest()


def body(text, after, before):
    return text.split(after, 1)[1].split(before, 1)[0]


class Builder:
    """Compile only the expression builders present in the Rust matcher."""
    def __init__(self, values):
        self.env = {**{v: v for v in values}, "zero": "(.num 0)", "one": "(.num 1)"}

    def expr(self, code):
        code = re.sub(r"\.clone\(\)|&|\s+", "", code)
        tokens = TOKENS.findall(code)
        if "".join(tokens) != code:
            raise ValueError(f"unsupported characters in {code}")
        it = iter(tokens)
        tok = next(it, None)

        def take(needed=None):
            nonlocal tok
            v = tok
            if v is None or (needed is not None and v != needed):
                raise ValueError(f"expected {needed}, found {v} in {code}")
            tok = next(it, None)
            return v

        def args(stop):
            out = []
            while tok != stop:
                out.append(parse())
                if tok == ",": take(",")
                elif tok != stop: raise ValueError(f"missing comma in {code}")
            take(stop)
            return out

        def parse():
            name = take()
            if name == "vec":
                take("!"); take("[")
                return args("]")
            if tok != "(":
                if name in self.env: return self.env[name]
                if name.startswith("Op::"): return "." + OPS[name[4:]]
                return {"Term::True": ".yes", "Term::False": ".no"}[name]
            take("(")
            vals = args(")")
            if name == "call":
                [actuals] = vals
                return f"(.call{len(actuals)} f {' '.join(actuals)})"
            op = {"bin": ".bin", "ite": ".ite", "eq": ".bin .eq", "le": ".bin .le",
                  "lt": ".bin .lt", "seq_get": ".bin .get", "ukehi::term::and": ".bin .conj"}[name]
            return f"({op} {' '.join(vals)})"

        ast = parse()
        if tok is not None:
            raise ValueError(f"extra token in {code}")
        return ast


def extract(src):
    bins = body(src, "fn classify(", "fn add(g:")
    power, bins = bins.split("    if let [v] = &xs[..]", 1)
    length, bins = bins.split("    if result != &Carrier::Prop", 1)
    marked, shortest = bins.split("        [s, at, v] =>", 1)
    patterns = []
    skeleton = bins
    for label, vars_, section, names in [
        ("power", "base n", power, ["valid","tail","expected"]),
        ("width", "v bound", length, ["next","exact"]),
        ("marked", "s at n b m v", marked, ["digit","tail","expected"]),
        ("short", "s at v b", shortest, ["valid","read","digit","tail","exact"]),
    ]:
        builder = Builder(vars_.split() + ["length"])
        builder.env["length"] = "(.len s)"
        for var in names:
            pattern = re.compile(r"\blet "+var+r" = ([^;]+);")
            matches = pattern.findall(section)
            if len(matches) != 1:
                raise ValueError(f"missing unique {label}.{var}")
            builder.env[var] = builder.expr(matches[0])
            section = pattern.sub(f"let {var} = __{label}_{var}__;", section)
        if label == "power":
            patterns.append(f"def powerGuard (base n : E) : E := {builder.env['valid']}")
        if label == "short":
            patterns.append(f"def bounds (s at_ : E) : E := {builder.env['valid'].replace(' at ', ' at_ ').replace(' at)', ' at_)')}")
        last = builder.env[names[-1]]
        last = re.sub(r"\bat\b", "at_", last)
        params = " ".join("at_" if v == "at" else v for v in vars_.split())
        patterns.append(f"def {label}Yes (f : Head) ({params} : E) : E :=\n  {last}")
        if label == "power": skeleton = section
        else: skeleton += section
    limits = RANGE.findall(src)
    if len(limits) != 2 or limits[0] != limits[1]:
        raise ValueError("inconsistent radix bounds")
    # The fingerprint covers the complete successful and failing arms, result
    # sorts, exact default branches, observed-body and fresh-parameter setup,
    # conjunct descent, and the constructors left outside the captured builders.
    skeleton = RANGE.sub("if !(__LIMITS__).contains(&base)", skeleton)
    helpers = src[:src.index("fn classify(")]
    source_hash = digest(helpers + skeleton)
    if source_hash != FINGERPRINT: raise ValueError(f"classifier control changed: {source_hash}")
    interval = (NATIVE / "instances.rs").read_text()
    read = "fn read(t:" + body(interval, "fn read(t:", "fn reads<'")
    cell = "pub(super) fn cell_interval<'" + body(interval, "pub(super) fn cell_interval<'", "// A list of integers reads")
    if digest(read + cell) != CELL: raise ValueError("whole-list interval matcher changed")
    return "\n".join(["/- Generated from the verifier's actual recursive expression builders. -/",
        "import audit.NativeProof.RadixSyntax", "namespace NativeProof.RadixSyntax", "",
        f"def minimum : Int := {limits[0][0]}", f"def maximum : Int := {limits[0][1]}",
        *patterns, "", "end NativeProof.RadixSyntax", ""])


FINGERPRINT = "2a8e46edebae2038ac46c64a977f6d2275eef525228046e14f108fb9a491a6a3"
CELL = "fadce4b46581b36bb2a1a2f737a17a3d8253859bd9e27d5f78203bb5a145d7c3"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--mutations", action="store_true")
    options = parser.parse_args()
    src = (NATIVE / "radix_equations.rs").read_text()
    generated = extract(src)
    if options.write: OUTPUT.write_text(generated)
    elif OUTPUT.read_text() != generated: raise SystemExit("radix syntax differs from the source match")
    if options.mutations:
        cases = [
            ("bin(Op::Mul, base, &tail)", "bin(Op::Add, base, &tail)", "RadixMatch"),
            ("let next = call(vec![bin(Op::Div, v, bound)])", "let next = call(vec![bin(Op::Mod, v, bound)])", "RadixMatch"),
            ("bin(Op::Add, m, &bin(Op::Mod, v, b))", "bin(Op::Sub, m, &bin(Op::Mod, v, b))", "RadixMatch"),
            ("let tail = call(vec![s.clone(), bin(Op::Add, at, &one)", "let tail = call(vec![s.clone(), bin(Op::Sub, at, &one)", "RadixMatch"),
        ]
        check_mutations(src, extract, OUTPUT.name, ["RadixMatchSource", "RadixMatch"], cases)


if __name__ == "__main__": main()
