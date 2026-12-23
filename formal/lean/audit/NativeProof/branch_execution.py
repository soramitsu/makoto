"""Prove that the checked Core assertion on the reached branch satisfies its released Ukehi obligation."""

import argparse
from copy import deepcopy
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

import mixed_receipt as receipt
from fixture_cli import lean_environment
from runtime_rvalues import check_slot_transfers
from runtime_arithmetic import BIG_BINARY, BIG_SHIFT, block

HERE = Path(__file__).resolve().parent
I32 = {"Int": "I32"}


def integer_expression(e):
    if e["ty"] != "MathInt":
        raise ValueError("expected a mathematical integer in the Core assertion")
    match e["kind"]:
        case {"Int": str(z)} if str(int(z)) == z:
            return f"(.lit ({z}))"
        case {"Lift": {"ty": ty, "kind": {"Local": i}}} if ty == I32 and i in [0, 1]:
            return f"(.lift {i})"
        case {"Binary": [op, a, b]} if op in {"Add", "Sub", "Mul"}:
            return f"(.binary .{op.lower()} {integer_expression(a)} {integer_expression(b)})"
    raise ValueError(f"unsupported Core assertion expression {e['kind']}")


def observe(function, obligation):
    if (function["params"] != [{"local": i, "mode": "Value"} for i in [0, 1]]
            or [l["ty"] for l in function["locals"]] != [I32, I32, "Bool"]
            or any(l["ghost"] or l["mutable"] for l in function["locals"])
            or function["requires"] or function["ensures"] or function["effects"] or function["decreases"]
            or function["intrinsic"] is not None or function["ret"] != "Unit"):
        raise ValueError("unexpected function signature, declarations or contracts")
    let, branch, ret = function["body"]
    match let["kind"], branch["kind"], ret["kind"]:
        case ({"Let": {"dst": 2, "rv": {"Binary": {"lhs": {"Copy": lhs}, "op": "Ge", "rhs": {"Copy": rhs}}}}},
              {"If": {"cond": {"Copy": 2}, "then_block": yes, "else_block": no}}, {"Return": {"value": None}}):
            if lhs not in [0, 1] or rhs not in [0, 1] or bool(yes) == bool(no):
                raise ValueError("expected one assertion arm and signed input operands")
        case _:
            raise ValueError("unrecognized Core assignment, arm condition or return")
    stmt, = yes or no
    name = function["name"]
    if obligation != f"{name['module']}::{name['name']}#s{stmt['site']}.assert.1":
        raise ValueError("the Core assertion site differs from the issued obligation")
    match stmt["kind"]:
        case {"Ghost": {"Assert": {"prop": {"ty": "Bool", "kind": {"Binary": ["Ge", a, b]}}, "hint": "Auto"}}}:
            return {"ASSERTION": f"⟨{integer_expression(a)},{integer_expression(b)}⟩",
                    "LEFT": str(lhs), "RIGHT": str(rhs), "ARM": str(bool(yes)).lower()}
    raise ValueError("unexpected statement at the observed assertion site")


def check_assignment_dispatch(machine):
    """Match the destination of Let and the two kinds of place assignment."""
    rules = [
        """StmtKind::Let { dst, rv } => {
            fr.slots[dst.index()] = self.rvalue(fr, s, *dst, rv)?;
            Ok(Step::Next)
        }""",
        """StmtKind::Assign { place, src } => {
            if place.proj.is_empty() {
                let value = self.operand_slot(fr, src)?;
                let Some(dst) = fr.slots.get_mut(place.local.index()) else { return internal("no such local") };
                *dst = value;
            } else {
                let v = self.operand(fr, src)?;
                Self::write_place(fr, place, v)?;
            }
            Ok(Step::Next)
        }""",
    ]
    text = " ".join(machine.split())
    if any(" ".join(rule.split()) not in text for rule in rules):
        raise ValueError("reference interpreter changed Let or assignment dispatch")


def check_interpreter(root):
    # Changes in these projected Rust rules require checking the corresponding
    # independent value and observation functions in BranchExecution.
    directory = root / "crates/makoto-interp/src"
    machine = (directory / "exec.rs").read_text()
    check_slot_transfers((directory / "value.rs").read_text(), machine)
    check_assignment_dispatch(machine)
    # Redirect the Let destination or exchange the projected/whole assignment routes.
    for old, new in [
        ("fr.slots[dst.index()] = self.rvalue(", "fr.slots[0] = self.rvalue("),
        ("if place.proj.is_empty() {\n                    let value = self.operand_slot(",
         "if !place.proj.is_empty() {\n                    let value = self.operand_slot("),
    ]:
        if machine.count(old) != 1:
            raise ValueError("ambiguous assignment mutation")
        try:
            check_assignment_dispatch(machine.replace(old, new))
        except ValueError:
            continue
        raise ValueError("changed assignment dispatch passed its source check")

    checks = {
        "exec.rs": [
            "Operand::Copy(l) => Self::slot_value(fr, *l).cloned(),",
            "let a = self.operand(fr, lhs)?; let b = self.operand(fr, rhs)?;",
            # The arbitrary-precision arms cannot match two machine words.
            "match (op, &a, &b) { " + " ".join((BIG_BINARY + BIG_SHIFT).split())
            + " (BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge, "
            "Value::Int(x, _), Value::Int(y, _)) => { Ok(Value::Bool(compare(*op, *x, *y))) }",
            "StmtKind::If { cond, then_block, else_block } => match self.operand(fr, cond)? { "
            "Value::Bool(true) => Ok(Step::Enter(then_block)), Value::Bool(false) => Ok(Step::Enter(else_block)),",
            "match step { Step::Next => {} Step::Enter(b) => fr.conts.push(Cont::Block { stmts: b, pc: 0 }),",
            "let s = &stmts[*pc];", "*pc += 1; self.tick()?; self.stmt(fr, s)?",
            "StmtKind::Ghost(k) => { if self.check { let mut bounds = Vec::new(); self.ghost(fr, s.site, s.span, k, &mut bounds)?; }",
            "GhostKind::Assert { prop, .. } => { let env = Env::new(&fr.slots, Some(&fr.entry)); "
            "let r = self.ev().with_bounds(bounds.clone()).truth(&env, prop); self.rec.check(assert_id, span, r, true); }",
        ],
        "value.rs": ["BinOp::Gt => a > b, _ => a >= b,"],
        "spec_eval.rs": [
            "SpecKind::Local(l) => self.local(env, *l),", "SpecKind::Lift(x) => self.eval(env, x),",
            "Add => x + y, Sub => x - y, Mul => x * y,", "Gt => x > y, _ => x >= y,",
        ],
    }
    for file, rules in checks.items():
        source = (directory / file).read_text()
        if file == "value.rs":
            source = block(source, "pub fn compare(op: BinOp, a: i128, b: i128) -> bool {")
        text = " ".join(source.split())
        for rule in rules:
            if rule not in text:
                raise ValueError(f"reference interpreter rule changed in {file}: {rule}")


def source(template, fields):
    for key, value in fields.items():
        template = template.replace("@" + key + "@", value)
    if re.search(r"@[A-Z]+@", template):
        raise ValueError("missing Core or Ukehi observation")
    return template


def interpreter(work):
    build = subprocess.check_output(
        ["cargo", "build", "--locked", "--offline", "-p", "makoto-interp", "--message-format=json"],
        cwd=receipt.core.ROOT, text=True)
    names = {"makoto_core", "makoto_interp", "serde_json"}
    libraries = {}
    for record in map(json.loads, build.splitlines()):
        if record.get("reason") == "compiler-artifact" and record["target"]["name"] in names:
            obj, = [Path(f) for f in record["filenames"] if f.endswith(".rlib")]
            libraries[record["target"]["name"]] = obj
    if libraries.keys() != names:
        raise ValueError("missing reference-interpreter dependency")
    executable = work / "trace-interpreter"
    args = ["rustc", "--edition=2021", HERE / "branch_execution.rs", "-o", executable,
            "-L", "dependency=" + str(libraries["serde_json"].parent)]
    for name, obj in libraries.items():
        args += ["--extern", f"{name}={obj}"]
    subprocess.run(args, check=True)
    return executable


def runtime_control(observer, core, fixture, expected_id, swapped=False, then=True, offset=1):
    program = dict(core, fns=[fixture if f["name"] == fixture["name"] else f for f in core["fns"]])
    output = subprocess.check_output([observer], input=json.dumps(program), text=True)
    records_by_input = list(map(json.loads, output.splitlines()))
    low, high = -2**31, 2**31 - 1
    expected_inputs = [(-1, 7), (7, 7), (9, 2), (low, high), (high, low), (low, low), (high, high)]
    if [(r[0], r[1]) for r in records_by_input] != expected_inputs:
        raise ValueError("the reference interpreter did not execute every boundary input")
    for x, y, held, failed, records in records_by_input:
        reached = ((y >= x) if swapped else (x >= y)) == then
        truth = 2*x - 2*y + offset >= 0
        expected = (int(reached and truth), int(reached and not truth), [expected_id] if reached and not truth else [])
        if (held, failed, records) != expected:
            raise ValueError(f"reference-interpreter trace differs for arguments {(x, y)}")


def qualify(work, makotoc, lean_bin, module_root):
    pkg = work / "mixedcheck"
    native_path = [p for p in os.get_exec_path() if os.path.isabs(p) and
                   not any(shutil.which(t, path=p) for t in ("lean", "lake", "elan"))]
    native = dict(os.environ, ELAN_HOME=str(work / "absent-elan"), PATH=os.pathsep.join(native_path))
    emitted = subprocess.check_output([makotoc, "emit-core", pkg], env=native)
    canonical = emitted.removesuffix(b"\n")
    ofuda = json.loads((pkg / "target/release/mixedcheck.ofuda").read_bytes())
    if "sha256:" + hashlib.sha256(b"makoto.core.v1\0" + canonical).hexdigest() != ofuda["core"]:
        raise ValueError("emitted Core digest differs from the independently verified release")
    core = json.loads(canonical)
    observer = interpreter(work)
    func, = [f for f in core["fns"] if f["name"] == {"name": "compare", "module": "main"}]
    trace = json.loads((work / "trace.json").read_bytes())
    (obligation,) = ofuda["obligations"]
    if trace["id"] != obligation["id"]:
        raise ValueError("the regenerated Ukehi obligation differs from the released obligation")
    binders = trace["mixedSource"]["binders"]
    if [k for _, k in binders] != ["Int", "Int", "Bool"]:
        raise ValueError("expected two integer parameter binders and a Boolean SSA result")
    ids = {key: str(ident) for key, (ident, _) in zip(("X", "Y", "SSA"), binders, strict=True)}
    template = (HERE / "BranchRelease.lean.in").read_text()
    env = lean_environment(lean_bin, work, module_root, receipt.core.FORMAL / ".lake/build/lib/lean")

    def compile_case(name, fn, success):
        code = source(template, ids | observe(fn, obligation["id"]))
        (work / (name + ".lean")).write_text(code)
        args = [lean_bin / "lean", "-DwarningAsError=true", "-o", name + ".olean", name + ".lean"]
        result = subprocess.run(args, env=env, cwd=work, capture_output=True, text=True)
        if success:
            if result.returncode:
                raise RuntimeError(result.stdout + result.stderr)
            subprocess.run([lean_bin / "leanchecker", name], env=env, cwd=work, check=True)
        elif not result.returncode or "error:" not in result.stdout + result.stderr:
            raise ValueError(f"the changed Core {name} did not fail its correspondence proof")

    runtime_control(observer, core, func, obligation["id"])
    compile_case("Branch", func, True)
    swapped = deepcopy(func)
    cmp = swapped["body"][0]["kind"]["Let"]["rv"]["Binary"]
    cmp["lhs"], cmp["rhs"] = cmp["rhs"], cmp["lhs"]
    runtime_control(observer, core, swapped, obligation["id"], swapped=True)
    compile_case("BranchOperands", swapped, False)
    wrong_arm = deepcopy(func)
    branch = wrong_arm["body"][1]["kind"]["If"]
    branch["then_block"], branch["else_block"] = branch["else_block"], branch["then_block"]
    runtime_control(observer, core, wrong_arm, obligation["id"], then=False)
    compile_case("BranchArm", wrong_arm, False)
    changed = deepcopy(func)
    assertion = changed["body"][1]["kind"]["If"]["then_block"][0]["kind"]["Ghost"]["Assert"]["prop"]
    constant = assertion["kind"]["Binary"][1]["kind"]["Binary"][2]["kind"]
    if constant != {"Int": "1"}:
        raise ValueError("unsupported mutation for this guarded source")
    constant["Int"] = "-1"
    runtime_control(observer, core, changed, obligation["id"], offset=-1)
    compile_case("BranchConstant", changed, False)
    print("Proved the reached Core assertion for every pair of i32 arguments from its native receipt. "
          "Swapped operands, the opposite branch and a changed assertion failed correspondence.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--qualified", type=Path, help="reuse a guarded fixture directory built by mixed_receipt.qualify")
    parser.add_argument("--kamotsu", type=Path, help="release compiler for the guarded fixture")
    parser.add_argument("--harness", type=Path, help="matching Kamotsu library test executable")
    parser.add_argument("--makotoc", type=Path, help="matching compiler for canonical Core emission")
    parser.add_argument("--lean-bin", type=Path, help="directory containing lean and leanchecker")
    parser.add_argument("--lean-path", type=Path, default=receipt.core.FORMAL / ".lake/build/lib/lean")
    args = parser.parse_args()
    check_interpreter(receipt.core.ROOT)
    makotoc = args.makotoc or receipt.dag.cargo_executable(
        ["build", "--release", "--locked", "--offline", "-p", "makotoc", "--bin", "makotoc"], "bin")
    lean = args.lean_bin or Path(subprocess.check_output(
        ["lake", "env", "which", "lean"], cwd=receipt.core.FORMAL,text=True).strip()).parent
    with tempfile.TemporaryDirectory(prefix="makoto-guarded-core-") as tmp:
        parent = Path(tmp).resolve()
        driver = shutil.copy2(makotoc, parent / "makotoc")
        work = parent / "guarded"
        if args.qualified:
            shutil.copytree(args.qualified, work, symlinks=True)
        else:
            work.mkdir()
            _, text, goal_id, kinds, count = next(f for f in receipt.FIXTURES if f[0] == "guarded")
            receipt.qualify(shutil.copy2(args.kamotsu or receipt.release_compiler(), parent / "kamotsu"),
                            shutil.copy2(args.harness or receipt.dag.lib_test_harness(), parent / "observer"),
                            lean.resolve(), args.lean_path.resolve(), work, text, goal_id, kinds, count, product_premise=False)
        qualify(work, driver, lean.resolve(), args.lean_path.resolve())


if __name__ == "__main__":
    main()
