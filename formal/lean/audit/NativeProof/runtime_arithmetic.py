"""Bind universal word-arithmetic proofs to the production Rust interpreter."""

import argparse
import os
import re
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]


def block(source, signature):
    if source.count(signature) != 1:
        raise ValueError(f"expected unique Rust item {signature}")
    start = source.index(signature)
    depth = 1
    for i in range(start + len(signature), len(source)):
        if source[i] == "{":
            depth += 1
        elif source[i] == "}":
            depth -= 1
            if depth == 0:
                return source[start : i + 1]
    raise ValueError("unclosed Rust item")


def run(directory, bounds, words):
    concrete = directory / "bounds.rs"
    concrete.write_text("impl IntTy {\n" + bounds + "\n}")
    symbolic = directory / "words.rs"
    symbolic.write_text(words)
    exe = directory / "runtime"
    subprocess.run(
        ["rustc", "--edition=2024", "-Dwarnings", str(HERE / "runtime_arithmetic.rs"), "-o", exe],
        env={
            **os.environ,
            "MAKOTO_ARITH_BOUNDS": str(concrete),
            "MAKOTO_ARITH_WORDS": str(symbolic),
        },
        check=True,
    )
    rows = subprocess.check_output([exe], text=True).splitlines()
    if len(rows) != 12 or rows[:6] != rows[6:]:
        raise ValueError("u64 and usize paths differ")
    return rows[:6:2], rows[1:6:2]


def comparison_paths(interp, machine):
    def compact(text):
        return re.sub(r"\s+", "", text)

    # Equality borrows two copied slots. Pointer identity implies value equality
    # for the derived Eq below. Only narrow integer operands reach arith.
    machine = re.sub(r"//[^\n]*", "", machine)
    equal = block(machine, "Rvalue::Binary { op: op @ (BinOp::Eq | BinOp::Ne), lhs, rhs } => {")
    binary = block(machine, "Rvalue::Binary { op, lhs, rhs } => {")
    if compact(equal + binary) not in compact(machine):
        raise ValueError("changed order of binary dispatch")
    pattern = """
        Rvalue::Binary { op: op @ (BinOp::Eq | BinOp::Ne), lhs, rhs } => {
            let equal = match (lhs, rhs) {
                (Operand::Copy(left), Operand::Copy(right)) => {
                    let a = Self::slot_value(fr, *left)?;
                    let b = Self::slot_value(fr, *right)?;
                    std::ptr::eq(a,b) || a == b
                }
                _ => self.operand(fr, lhs)? == self.operand(fr, rhs)?,
            };
            Ok(Value::Bool(if *op == BinOp::Eq { EQ } else { NE }))
        }
        Rvalue::Binary { op, lhs, rhs } => {
            let a = self.operand(fr, lhs)?;
            let b = self.operand(fr, rhs)?;
            match (op, &a, &b) {
                (BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge, Value::Int(x,_), Value::Int(y,_)) => {
                    Ok(Value::Bool(compare(*op,*x,*y)))
                }
                (BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge, _, _) => {
                    let ((x,_),(y,_)) = (Self::big_of(&a)?,Self::big_of(&b)?);
                    Ok(Value::Bool(compare_big(*op,&x,&y)))
                }
                (_,Value::Int(x,t),Value::Int(y,_)) if !t.is_wide() => {
                    arith(*op,*t,*x,*y).map(|r| Value::Int(r,*t)).map_err(|c| Self::fault(fr,s,c))
                }
                _ => {
                    let ((x,t),(y,_)) = (Self::big_of(&a)?,Self::big_of(&b)?);
                    arith_wide(*op,t,&x,&y).map(|r| Value::int_big(r,t)).map_err(|c| Self::fault(fr,s,c))
                }
            }
        }
    """
    match = re.escape(compact(pattern)).replace("EQ", "(!?equal)").replace("NE", "(!?equal)")
    selected = re.fullmatch(match, compact(equal + binary))
    if not selected:
        raise ValueError("unsupported source operand or binary dispatch")
    value = compact(block(interp, "#[derive(Clone, Debug, PartialEq, Eq)]\npub enum Value {"))
    if not all(v in value for v in ("Bool(bool),", "Int(i128,IntTy),", "Array(Vec<Value>),")):
        raise ValueError("runtime Boolean, integer or array payload changed")
    op = block(interp, "pub fn compare(op: BinOp, a: i128, b: i128) -> bool {")
    arms = re.fullmatch(r".*?matchop\{(.*)\}\}", compact(op))[1]
    pairs = [
        re.fullmatch(r"(BinOp::(?:Eq|Ne|Lt|Le|Gt|Ge)|_)=>a(==|!=|<|<=|>|>=)b", x)
        for x in arms.removesuffix(",").split(",")
    ]
    if not all(pairs) or pairs[-1][1] != "_" or any(p[1] == "_" for p in pairs[:-1]):
        raise ValueError("unrecognized integer comparison")
    mapping = {p[1]: p[2] for p in pairs}
    if len(mapping) != len(pairs):
        raise ValueError("duplicate comparison arm")
    symbols = {"==": "=", "!=": "≠", "<=": "≤", ">=": "≥", "<": "<", ">": ">"}
    out = "inductive Relation where | lt | le | gt | ge deriving DecidableEq\n\n"
    out += "def ordered (op : Relation) (a b : Int) : Bool :=\n  match op with\n"
    for name in ("Lt", "Le", "Gt", "Ge"):
        out += f"  | .{name.lower()} => decide (a {symbols[mapping.get('BinOp::' + name, mapping['_'])]} b)\n"
    polarities = ["same" if x == "equal" else "!same" for x in selected.groups()]
    return out, f"if neg then {polarities[1]} else {polarities[0]}"


def main():
    opts = argparse.ArgumentParser(description=__doc__)
    opts.add_argument("--write", action="store_true")
    args = opts.parse_args()
    core = (ROOT / "crates/makoto-core/src/ty.rs").read_text()
    interp = (ROOT / "crates/makoto-interp/src/value.rs").read_text()
    bounds = "\n".join(
        block(core, f"pub fn {sig} {{")
        for sig in (
            "bits(self) -> u32",
            "signed(self) -> bool",
            "min(self) -> i128",
            "max(self) -> i128",
        )
    )
    helpers = "\n".join(
        block(core, f"pub fn {sig} {{")
        for sig in (
            "contains(self, v: i128) -> bool",
            "checked_mul(self, a: i128, b: i128) -> Option<i128>",
        )
    )
    # The checker only executes u64 and usize, both through the non-wide
    # dispatch. Check the exact guard and specialize contains to that arm.
    wide = block(core, "pub fn is_wide(self) -> bool {")
    if re.sub(r"\s+", "", wide) != "pubfnis_wide(self)->bool{matches!(self,IntTy::U128|IntTy::I128)}":
        raise ValueError("unsupported wide word selection")
    contained = block(helpers, "match self {")
    narrow = re.fullmatch(r"match\s+self\s*\{\s*IntTy::U128\s*=>\s*v\s*>=\s*0,\s*_\s*=>\s*([^,{}]+),\s*\}", contained)
    if not narrow:
        raise ValueError("unsupported word membership dispatch")
    helpers = helpers.replace(contained, narrow[1])
    code = block(
        interp, "pub fn arith(op: BinOp, t: IntTy, a: i128, b: i128) -> Result<i128, FaultClass> {"
    )
    # Preserve the prelude and the first three complete match arms. Reject an
    # earlier wildcard or guard so it cannot shadow one of these operators.
    end = re.search(r"^\s*BinOp::AddWrap\s*=>", code, re.MULTILINE)
    if not end:
        raise ValueError("unsupported interpreter dispatch")
    selected = code[: end.start()]
    arms = re.findall(r"^\s*([^\n]+?)\s*=>", selected, re.MULTILINE)
    if arms != ["BinOp::Add", "BinOp::Sub", "BinOp::Mul"] or selected.count("match op {") != 1:
        raise ValueError("unexpected arithmetic dispatch")
    words = (
        ("impl Ty {\n" + helpers + "\n}\n" + selected + "\n}}")
        .replace("i128", "Word")
        .replace("t: IntTy", "t: Ty")
    )
    # Other imports, calls or integer operations must acquire semantics before
    # they can enter a symbolic run. The concrete bounds methods compile over
    # real Rust integers and only their exact constants cross this interface.
    names = set(re.findall(r"\b[A-Za-z_]\w*\b", words))
    allowed = set(
        "impl Ty pub fn contains self v Word bool min max checked_mul a b Option filter arith op BinOp t Result FaultClass let fit if Ok else Err Overflow match Add Sub Mul ok_or".split()  # noqa: SIM905
    )
    if names - allowed:
        raise ValueError(f"unsupported symbolic arithmetic: {sorted(names - allowed)}")
    with tempfile.TemporaryDirectory(prefix="makoto-runtime-paths-") as tmp:
        directory = Path(tmp)
        branches, host = run(directory, bounds, words)
        mutant = run(directory, bounds, words.replace("fit(a + b)", "fit(a - b)"))[0][0]
    text = "-- Generated by runtime_arithmetic.py from the Rust interpreter.\nnamespace NativeProof.RuntimeWord\n\n"
    text += "inductive Op where | add | sub | mul deriving DecidableEq\n\n"
    text += "def execute (op : Op) (a b : Int) : Option Int :=\n  match op with\n"
    text += "".join(
        f"  | .{key} => {expr}\n" for key, expr in zip(["add", "sub", "mul"], branches, strict=True)
    )
    text += "\ndef hostSafe (op : Op) (a b : Int) : Prop :=\n  match op with\n"
    text += "".join(
        f"  | .{key} => {expr}\n" for key, expr in zip(["add", "sub", "mul"], host, strict=True)
    )
    dispatch = (ROOT / "crates/makoto-interp/src/exec.rs").read_text()
    ordered, equal = comparison_paths(interp, dispatch)
    _, wrong_equal = comparison_paths(
        interp,
        dispatch.replace(
            "if *op == BinOp::Eq { equal }", "if *op == BinOp::Eq { !equal }"
        ),
    )
    if wrong_equal == equal:
        raise ValueError("missing equality mutant")
    text += "\n" + ordered
    text += f"\ndef equalValue (neg same : Bool) : Bool := {equal}\n"
    text += f"\ndef mutatedEquality (neg same : Bool) : Bool := {wrong_equal}\n"
    text += (
        f"\ndef mutatedAdd (a b : Int) : Option Int := {mutant}\n\nend NativeProof.RuntimeWord\n"
    )
    path = HERE / "RuntimeWordSource.lean"
    if args.write:
        path.write_text(text)
    elif path.read_text() != text:
        raise SystemExit("Rust arithmetic changed; regenerate and prove RuntimeWordSource.lean")
    print(
        "Matched symbolic u64/usize arithmetic paths, binary value dispatch, integer comparison arms and two Rust mutations."
    )


if __name__ == "__main__":
    main()
