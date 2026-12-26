"""Connect the compiled scalar countdown loop, its Ukehi obligations and reached Core states."""
import argparse
from copy import deepcopy
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from fixture_cli import lean_environment, rehearsal_flags

import branch_execution
import loop_goals
from runtime_arithmetic import block
from runtime_frames import fold_gate
import mixed_receipt as mixed
import receipt_identity as identity

HERE = Path(__file__).resolve().parent
UINT = {"Int": "U32"}
SOURCE = """fn countdown(n: u32) {
    let mut i: u32 = n;
    while i > 0
        invariant i <= n
        decreases i as int
    {
        i -= 1;
    }
    assert i == 0;
}
fn main() { countdown(3); }
"""
RELATION = {"Le": "le", "Lt": "lt", "Ge": "ge", "Gt": "gt", "Eq": "equal", "Ne": "unequal"}


def lit(s):
    n = mixed.dag.integer(s)
    if not 0 <= n < 2**32:
        raise ValueError("literal outside u32")
    return f"(.lit {n})"


def operand(term, slots):
    match term:
        case {"Copy": int(i)} if i in slots:
            return slots[i]
        case {"Const": {"Int": {"ty": "U32", "value": str(s)}}}:
            return lit(s)
    raise ValueError(f"unexpected Core operand {term}")


def spec(e, slots):
    op = e["kind"]
    if e["ty"] == "MathInt" and "Lift" in op:
        return spec(op["Lift"], slots)
    if e["ty"] != UINT:
        raise ValueError("expected a u32 value")
    match op:
        case {"Local": int(i)} if i in slots:
            return slots[i]
        case {"Int": str(s)}:
            return lit(s)
    raise ValueError(f"unexpected Core expression {e}")


def test(e, slots):
    op, a, b = e["kind"]["Binary"]
    if e["ty"] != "Bool":
        raise ValueError("expected a predicate")
    return f"⟨.{RELATION[op]},{spec(a,slots)},{spec(b,slots)}⟩"


def observe(program):
    (f,) = [f for f in program["fns"] if f["name"] == {"module": "main", "name": "countdown"}]
    if ([v["ty"] for v in f["locals"]] != [UINT, UINT, "Bool", UINT, UINT]
            or [v["mutable"] for v in f["locals"]] != [False,True,False,False,False]
            or any(v["ghost"] for v in f["locals"]) or f["params"] != [{"local": 0, "mode": "Value"}]
            or f["requires"] or f["ensures"] or f["effects"] or f["decreases"] or f["ret"] != "Unit"
            or f["intrinsic"] is not None):
        raise ValueError("unsupported loop parameters, locals or contracts")
    init, loop, assertion, ret = f["body"]
    c = loop["kind"]["While"]
    head, = c["head"]
    load, update, assign = c["body"]
    invariant, = c["invariants"]
    measure, = c["decreases"]
    slots = {0: "(.lift 0)", 1: "(.lift 1)"}
    if (init["kind"]["Let"]["dst"] != 1 or head["kind"]["Let"]["dst"] != 2 or c["cond"] != {"Copy": 2}
            or update["kind"]["Let"]["dst"] != 4 or assign["kind"]["Assign"] !=
            {"place":{"local":1,"proj":[]},"src":{"Copy":4}} or ret["kind"] != {"Return":{"value":None}}
            or invariant["origin"] != "Inline"):
        raise ValueError("the core loop changes an unsupported slot or control edge")
    match load["kind"]:
        case {"Let": {"dst": 3, "rv": {"Load": {"local": int(slot), "proj": []}}}} if slot in slots:
            loaded = slots[slot]
        case _:
            raise ValueError("unexpected source of the assignment")
    initial = operand(init["kind"]["Let"]["rv"]["Use"], {0:slots[0]})
    h = head["kind"]["Let"]["rv"]["Binary"]
    cond = f"⟨.{RELATION[h['op']]},{operand(h['lhs'],slots)},{operand(h['rhs'],slots)}⟩"
    u = update["kind"]["Let"]["rv"]["Binary"]
    if u["op"] not in {"Sub","Add","Mul"}:
        raise ValueError("unsupported u32 assignment operation")
    body_slots = {**slots,3:loaded}
    change = f"(.binary .{u['op'].lower()} {operand(u['lhs'],body_slots)} {operand(u['rhs'],body_slots)})"
    prop = assertion["kind"]["Ghost"]["Assert"]
    if prop["hint"] != "Auto":
        raise ValueError("unexpected assertion hint")
    code = "⟨" + ",".join([initial,cond,change,test(invariant["prop"],slots),spec(measure,slots),test(prop["prop"],slots)]) + "⟩"
    # This projection traverses all statements and rejects extra operations.
    stmts = "[.letv,.loop [.letv] [.letv,.letv,.assign],.ghost .assertion,.ret]"
    labels = {"entry": (loop,"invariant_entry"), "preserved": (loop,"invariant_preserved"),
              "descent": (loop,"termination"), "overflow": (update,"overflow"), "assertion": (assertion,"assert")}
    ids = {k:f"main::countdown#s{site['site']}.{cls}.1" for k,(site,cls) in labels.items()}
    return code, stmts, ids


def proof(program, inventory):
    code, stmts, ids = observe(program)
    entries = dict(inventory["statements"])
    if len(entries) != 5 or set(entries) != set(ids.values()):
        raise ValueError("released obligation sites differ from the Core instructions")
    goals = [f"theorem {k} : {entries[v]} := by\n  intros\n  first | omega | (subst_vars; simp_all <;> omega)"
             for k,v in ids.items()]
    return (HERE/"LoopExecutionRelease.lean.in").read_text().replace("@CODE@",code).replace("@STMTS@",stmts).replace(
        "@GOALS@", "\n\n".join(goals))


def check_module(work, lean_bin, lean_path, name, text, valid):
    env = lean_environment(lean_bin, work, lean_path, mixed.core.FORMAL/".lake/build/lib/lean")
    (work/f"{name}.lean").write_text(text)
    run = subprocess.run([lean_bin/"lean","-DwarningAsError=true","-o",f"{name}.olean",f"{name}.lean"],cwd=work,
                         env=env,capture_output=True,text=True)
    if valid:
        if run.returncode:
            raise RuntimeError(run.stdout+run.stderr)
        subprocess.run([lean_bin/"leanchecker",name],cwd=work,env=env,check=True)
    elif not run.returncode or "error:" not in run.stdout+run.stderr:
        raise ValueError(f"changed {name} passed its source-execution proof")


def build_interpreter(work):
    records = subprocess.check_output(["cargo","build","--locked","--offline","-p","makoto-interp",
                                       "--message-format=json"], cwd=mixed.core.ROOT, text=True)
    deps = {}
    for event in map(json.loads, records.splitlines()):
        if event.get("reason") == "compiler-artifact" and event["target"]["name"] in {
                "makoto_core", "makoto_interp", "serde_json"}:
            deps[event["target"]["name"]], = [Path(f) for f in event["filenames"] if f.endswith(".rlib")]
    executable = work / "execute-loop"
    args = ["rustc","--edition=2021",HERE/"loop_execution.rs","-o",executable,"-L",
            "dependency="+str(deps["serde_json"].parent)]
    for name, lib in deps.items():
        args += ["--extern",f"{name}={lib}"]
    subprocess.run(args,check=True)
    return executable


def runtime(executable, core, assertion_id, guard, result):
    output = subprocess.check_output([executable], input=json.dumps(core), text=True)
    observations = list(map(json.loads,output.splitlines()))
    if [row[0] for row in observations] != [0,1,2,17,128]:
        raise ValueError("missing runtime inputs")
    for n,held,failed,violations in observations:
        steps = max(n-guard,0)
        violation = n-steps != result
        # One entry, a preserved invariant and decrease per back-edge, and one exit assertion.
        if (held,failed,violations) != (2+2*steps-int(violation),int(violation),[assertion_id] if violation else []):
            raise ValueError(f"reference interpreter disagrees at n={n}: {(held, failed, violations)}")


def negative_source(work, native, cli, pkg, name, old, new, assertion_id):
    changed = work/name
    shutil.copytree(pkg,changed,ignore=shutil.ignore_patterns("target","Kamotsu.lock"))
    if SOURCE.count(old) != 1:
        raise ValueError(f"missing source edit for {name}")
    (changed/"src/main.mkt").write_text(SOURCE.replace(old,new))
    run = subprocess.run([cli,"--package",changed,"check"],env=native,cwd=work,text=True,capture_output=True)
    if run.returncode != 1 or f"open obligation `{assertion_id}`" not in run.stderr:
        raise ValueError(f"the compiler did not refuse the changed exit assertion:\n{run.stderr}")


def check_driver(execute):
    # Continuations run Top (invariants and measure), Head (test), then Body
    # (back edge). Pin the driver too, including the initial phase and PC.
    body = "\n".join(block(execute, signature) for signature in (
        "pub(crate) fn run_frames(&mut self, frames: &mut Vec<Frame<'p>>) -> X<Event<'p>> {",
        "fn loop_step(&mut self, fr: &mut Frame<'p>) -> X<Step<'p>> {",
        "fn measure(&self, env: &Env, ms: &[Spec]) -> Result<Vec<BigInt>, Stop> {",
        "fn descends(old: &[BigInt], new: &[BigInt]) -> bool {",
    ))
    if hashlib.sha256(body.encode()).hexdigest() != "2b372e0a1a9abd539250a5118d4ecab00aa6e91322eeb777b063c443d7577083":
        raise ValueError("review the reference interpreter's loop execution and contract-event order")


def check_interpreter():
    # The branch audit checks the whole-local assignment used on the back-edge.
    branch_execution.check_interpreter(mixed.core.ROOT)
    if loop_goals.extract(loop_goals.SOURCE.read_text()) != loop_goals.OUTPUT.read_text():
        raise ValueError("Ukehi's loop obligation rules have changed")
    root = mixed.core.ROOT / "crates/makoto-interp/src"
    execute = (root / "exec.rs").read_text()
    # The countdown body has no calls. It cannot enter Step::Descend, so
    # the fold stack must start empty and the normal return arm must run.
    fold_gate((root / "exec/fold.rs").read_text())
    check_driver(execute)
    for old, new in [
        ("phase: LoopPhase::Top, first: true", "phase: LoopPhase::Head, first: true"),
        ("*phase = LoopPhase::Body;", "*phase = LoopPhase::Top;"),
        ("Ok(descends(old, new))", "Ok(descends(new, old))"),
        ("Step::Return(v) if folds.depth() != 0", "Step::Return(v) if folds.depth() == 0"),
    ]:
        if execute.count(old) != 1:
            raise ValueError(f"expected one loop control site: {old}")
        try:
            check_driver(execute.replace(old, new))
        except ValueError:
            continue
        raise ValueError(f"changed loop control passed the driver check: {new}")
    rules = {
        "exec.rs": ["StmtKind::While { .. } => Ok(Step::Loop(s)),",
                    "Rvalue::Load(pl) => Self::read_place(fr, pl),",
                    "return n < o && !o.is_negative();"],
        "value.rs": ["let fit = |v: i128| if t.contains(v) { Ok(v) } else { Err(FaultClass::Overflow) };",
                     "BinOp::Sub => fit(a - b),"],
    }
    for file, required in rules.items():
        source = (root / file).read_text()
        if file == "value.rs":
            source = block(source, "pub fn arith(op: BinOp, t: IntTy, a: i128, b: i128) -> Result<i128, FaultClass> {")
        text = " ".join(source.split())
        if any(rule not in text for rule in required):
            raise ValueError(f"changed reference interpreter operand or assignment rule in {file}")


def qualify(work, cli, compiler, harness, lean_bin, lean_path):
    check_interpreter()
    path = [p for p in os.get_exec_path() if os.path.isabs(p)
            and not any(shutil.which(t,path=p) for t in ("lean","elan","lake"))]
    native = dict(os.environ,PATH=os.pathsep.join(path),ELAN_HOME=str(work/"absent-elan"),KAMOTSU_EVIDENCE_CACHE="off")
    subprocess.run([cli,"new","loopcheck"],cwd=work,env=native,check=True)
    pkg = work/"loopcheck"
    (pkg/"src/main.mkt").write_text(SOURCE)
    cmd = [cli,"--package",pkg]
    subprocess.run([*cmd,"build","--release", *rehearsal_flags(cli)],cwd=work,env=native,check=True)
    artifact = pkg/"target/release/loopcheck"
    archive = artifact.with_suffix(".ofuda")
    subprocess.run([*cmd,"verify", *rehearsal_flags(cli),archive,artifact],cwd=work,env=native,check=True)
    ofuda = json.loads(archive.read_bytes())
    source = subprocess.check_output([compiler,"emit-core",pkg],cwd=work,env=native).removesuffix(b"\n")
    if identity.tagged("core",source) != ofuda["core"] or ofuda["assumptions"] or any(
            o["axioms"] for o in ofuda["obligations"]):
        raise ValueError("the Core digest or assumption ledger differs from the expected release")
    core = json.loads(source)
    trace = work/"inventory.json"
    obs = dict(native,MAKOTO_AUDIT_PACKAGE=str(pkg),MAKOTO_AUDIT_TRACE=str(trace))
    obs.pop("MAKOTO_AUDIT_GOAL",None)
    subprocess.run([harness,"--exact",identity.OBSERVER,"--ignored"],env=obs,check=True)
    inventory = json.loads(trace.read_bytes())
    identity.check(ofuda,inventory,lambda key:(archive.with_suffix(".evidence")/key).read_bytes())
    check_module(work,lean_bin,lean_path,"Executed",proof(core,inventory),True)
    (_,_,ids) = observe(core)
    observer = build_interpreter(work)
    runtime(observer,core,ids["assertion"],0,0)
    for name,old,new in (("Guard","while i > 0","while i > 1"),("Assertion","assert i == 0","assert i == 1")):
        negative_source(work,native,cli,pkg,name,old,new,ids["assertion"])
        changed = deepcopy(core)
        f, = [f for f in changed["fns"] if f["name"] == {"module":"main","name":"countdown"}]
        if name == "Guard":
            guard = f["body"][1]["kind"]["While"]["head"][0]["kind"]["Let"]["rv"]["Binary"]
            guard["rhs"]["Const"]["Int"]["value"] = "1"
        else:
            assertion = f["body"][2]["kind"]["Ghost"]["Assert"]["prop"]["kind"]["Binary"]
            assertion[2]["kind"]["Int"] = "1"
        runtime(observer,changed,ids["assertion"],int(name=="Guard"),int(name=="Assertion"))
        check_module(work,lean_bin,lean_path,name,proof(changed,inventory),False)
    print("Checked 5 released obligations, the assignment on each back-edge, and the exit assertion for all u32 inputs. "
          "Both source edits left the assertion open. Modified Core failed the correspondence proof and its "
          "assertion failed in the reference interpreter.")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("kamotsu","makotoc","harness","lean-bin"):
        p.add_argument("--"+name,type=Path)
    p.add_argument("--lean-path",type=Path,default=mixed.core.FORMAL/".lake/build/lib/lean")
    args = p.parse_args()
    cli = (args.kamotsu or mixed.release_compiler()).resolve(strict=True)
    compiler = (args.makotoc or mixed.dag.cargo_executable(
        ["build","--release","--locked","--offline","-p","makotoc","--bin","makotoc"],"bin")).resolve(strict=True)
    harness = (args.harness or mixed.dag.lib_test_harness()).resolve(strict=True)
    lean_bin = args.lean_bin or Path(subprocess.check_output(
        ["lake","env","which","lean"],cwd=mixed.core.FORMAL,text=True).strip()).parent
    with tempfile.TemporaryDirectory(prefix="makoto-loop-execution-") as tmp:
        work = Path(tmp).resolve()
        qualify(work,shutil.copy2(cli,work/"kamotsu"),shutil.copy2(compiler,work/"makotoc"),
                shutil.copy2(harness,work/"observer"),lean_bin.resolve(),args.lean_path.resolve())


if __name__ == "__main__":
    main()
