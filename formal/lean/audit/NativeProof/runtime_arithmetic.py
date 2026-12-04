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

    # The binary executor resolves both operands before testing the opcode,
    # compares whole values for equality, and passes the left type and both
    # unboxed integers to arith. Preserve operand order and the selected arms.
    dispatch = compact(block(machine, "Rvalue::Binary { op, lhs, rhs } => {"))
    pattern = (
        r"Rvalue::Binary\{op,lhs,rhs\}=>\{leta=self\.operand\(fr,lhs\)\?;letb=self\.operand\(fr,rhs\)\?;matchop\{"
        r"BinOp::Eq=>Ok\(Value::Bool\(a(==|!=)b\)\),BinOp::Ne=>Ok\(Value::Bool\(a(==|!=)b\)\),"
        r"BinOp::Lt\|BinOp::Le\|BinOp::Gt\|BinOp::Ge=>\{let\(\(x,_\),\(y,_\)\)=\(Self::int_of\(&a\)\?,Self::int_of\(&b\)\?\);"
        r"Ok\(Value::Bool\(compare\(\*op,x,y\)\)\)\}"
        r"_=>\{let\(\(x,t\),\(y,_\)\)=\(Self::int_of\(&a\)\?,Self::int_of\(&b\)\?\);"
        r"arith\(\*op,t,x,y\)\.map\(\|r\|Value::Int\(r,t\)\)\.map_err\(\|c\|Self::fault\(fr,s,c\)\)\}\}\}"
    )
    selected = re.fullmatch(pattern, dispatch)
    if not selected:
        raise ValueError("unsupported source operand or binary dispatch")
    expected_int = 'fnint_of(v:&Value)->X<(i128,IntTy)>{matchv{Value::Int(x,t)=>Ok((*x,*t)),_=>internal("anintegeroperandisnotaninteger"),}}'
    if compact(block(machine, "fn int_of(v: &Value) -> X<(i128, IntTy)> {")) != expected_int:
        raise ValueError("integer operand extraction changed")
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
    polarities = ["same" if x == "==" else "!same" for x in selected.groups()]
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
            "BinOp::Eq => Ok(Value::Bool(a == b))", "BinOp::Eq => Ok(Value::Bool(a != b))"
        ),
    )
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
