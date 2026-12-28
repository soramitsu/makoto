"""Rebuild the extended Core data semantics and compare it with the Rust interpreter."""
import argparse
from collections import Counter
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

import raw_data as data

control, rust, machine, check, digest = data.control, data.rust, data.machine, data.check, data.digest
HERE, ROOT = data.HERE, data.ROOT
MODULES = ["DataFull"+name for name in """Number Arith Words Store Drive Rule Ops Conserve Run
Switch Faults Range Agree Instance""".split()]
VM, HARNESS = "DataFullVM.lean", "data_full.rs"
VALUE, EXEC = "crates/makoto-interp/src/value.rs", rust.EXEC
SPACE = "Makoto.S1.Raw.Full."
PIN = "8938dca50b7c307f9efd9844e13429ebb79bdf5a85010a2d4802f2635ebc4509"


def sources():
    return {name:(HERE/(name+".lean")).read_text() for name in MODULES}


def parents(new):
    """The older modules that the new ones import."""
    plan = (HERE/"data_cases/prefix.plan").read_text().splitlines()
    old = {**control.sources(), **data.sources(),
           **{name:(HERE/path).read_text() for _,kind,name,path in map(str.split,plan) if kind=="new"}}
    used = machine.closure({**old,**new},list(new))
    return {name:text for name,text in used.items() if name not in new}


def theorems(new):
    result = []
    for name, text in new.items():
        space = SPACE+("Example." if name == "DataFullInstance" else "")
        result.extend(space+key for key in re.findall(r"^theorem (\S+)",text,re.M))
    return result


def audit(new):
    leaves = set(new)-{d for text in new.values() for d in machine.scalar.imports(text)}
    return machine.scalar.verified.theorem_audit(MODULES,theorems(new),sorted(leaves))


# A changed definition, and the theorem that must be the first to fail.
PROOFS = {
    "ShiftBound": ("DataFullNumber","if 0 ≤ k ∧ k < w then","if 0 ≤ k ∧ k ≤ w then","DataFullArith","countedError"),
    "LowestQuotient": ("DataFullNumber","if b = 0 ∨ (lowest sg w a ∧ b = -1) then","if b = 0 then",
                       "DataFullArith","dividedError"),
    "CastWraps": ("DataFullNumber",".ok (wrap sg w a) else exact sg w a",".ok (wrap sg w a) else .ok (wrap sg w a)",
                  "DataFullArith","convertOk"),
    "SumIsDifference": ("DataFullNumber",".AddWrap => .ok (wrap sg w (a+b))",".AddWrap => .ok (wrap sg w (a-b))",
                        "DataFullWords","machineBits"),
    "XorIsOr": ("DataFullNumber","word w a ^^^ word w b","word w a ||| word w b","DataFullWords","machineBits"),
    "Complement": ("DataFullNumber","(2^w - 1 - word w a : Nat)","(2^w - word w a : Nat)","DataFullWords","notBits"),
    "LogicalShift": ("DataFullWords",".Shr => if sg then x.sshiftRight n else x >>> n",".Shr => x >>> n",
                     "DataFullWords","machineBits"),
    "FreeStep": ("DataFullDrive","(cur.fetch x).isSome && decide (b.steps ≤ c.ticks)",
                 "(cur.fetch x).isSome && decide (b.steps < c.ticks)","DataFullRule","exhausted"),
    "LostPayload": ("DataFullOps","return (.node .some [x],t)","return (.node .some [empty],t)",
                    "DataFullConserve","computed"),
    "CopiedBox": ("DataFullOps","require (x.owners.isEmpty || len == 1)","require true","DataFullConserve","computed"),
    "KeptSource": ("DataFullOps","return (v,← s.replace i empty)","return (v,s)","DataFullConserve","operandCount"),
    "ForgottenPart": ("DataFullOps","{t with retired := lost xs ++ t.retired}","t","DataFullConserve","selectKept"),
    "RetiredTwice": ("DataFullOps","if b.isNone then x.owners else []","x.owners","DataFullConserve","boundCount"),
    "NextArm": ("DataFullOps","(parts p v).map (i,·)","(parts p v).map (i+1,·)","DataFullConserve","picked"),
    "NegationWraps": ("DataFullOps","(← exact true (Data.bits t) (-n))","(wrap true (Data.bits t) (-n))",
                      "DataFullFaults","unaryRaises"),
    "BoundEdge": ("DataFullOps","decide (0 ≤ i ∧ i < (w.hi-w.lo : Nat))","decide (0 ≤ i ∧ i ≤ (w.hi-w.lo : Nat))",
                  "DataFullFaults","performBreaks"),
    "ReversedRange": ("DataFullOps","decide (0 ≤ i ∧ i ≤ j ∧ j ≤ (w.hi-w.lo : Nat))","decide (0 ≤ i ∧ 0 ≤ j ∧ j ≤ (w.hi-w.lo : Nat))",
                      "DataFullFaults","performBreaks"),
    "KeptRow": ("DataFullStore","(← w.fill (List.replicate (w.hi-w.lo) empty))","(← w.fill w.value.children)",
                "DataFullStore","takeEvery"),
    "FilledRow": ("DataFullStore"," ∧ w.value.owners.isEmpty)",")","DataFullConserve","giveCount"),
    "SwappedBodies": ("DataFullInstance","[⟨.Bind 1 [none,some 1],full⟩,⟨.Bind 0 [],bare⟩]",
                      "[⟨.Bind 1 [none,some 1],bare⟩,⟨.Bind 0 [],full⟩]","DataFullInstance","certificate"),
    "OtherBox": ("DataFullInstance","v = .node .some [kept b y] ∧ t.retired = [a]",
                 "v = .node .some [kept b y] ∧ t.retired = [b]","DataFullInstance","certificate"),
}

# A changed interpreter, and the program whose comparison must fail.
RUNS = {
    "RoundToZero": (VALUE,"Ok(a >> b)","Ok(a / (1i128 << b))","int_I8"),
    "LowestQuotient": (VALUE,"b == 0 || (t.signed() && a == t.min() && b == -1)","b == 0","int_I8"),
    "ShiftBound": (VALUE,"""        BinOp::Shr => {
            if b < 0 || b >= t.bits() as i128 {""","""        BinOp::Shr => {
            if b < 0 || b > t.bits() as i128 {""","int_U16"),
    "WideCast": (VALUE,"BigInt::from(b as i128)","BigInt::from(b)","int_I128"),
    "LastArm": (EXEC,"for arm in arms {\n                    match switch_matches",
                "for arm in arms.iter().rev() {\n                    match switch_matches","literal_I8"),
    "ReversedPayload": (EXEC,"binds.iter().zip(payload).filter_map","binds.iter().zip(payload.into_iter().rev()).filter_map",
                        "enum_look enum_pick"),
}


def production():
    """The manifests, and the sources of the crates that the harness links.
    The front end is a development dependency of the interpreter."""
    linked = ("base","core","validate","interp")
    used = set(re.findall(r"\bmakoto_(\w+)",(HERE/HARNESS).read_text()))
    check(used <= set(linked),f"{HARNESS} uses {used}")
    folders = tuple(f"crates/makoto-{name}/" for name in linked)
    return {path:value for path,value in control.production().items()
            if path.endswith(("Cargo.toml","Cargo.lock")) or path.startswith(folders)}


def inputs(new, old):
    return dict(lean=machine.digests(new),parents=machine.digests(old),audit=digest(audit(new).encode()),
                exercise=digest((HERE/VM).read_bytes()),harness=digest((HERE/HARNESS).read_bytes()),
                rust=production(),
                controls=digest(json.dumps([PROOFS,RUNS],sort_keys=True).encode()))


def files(folder):
    return {p.name:p.read_bytes() for p in sorted(folder.iterdir())}


# The arithmetic of every scalar row, recomputed with Python integers.

def limits(ty):
    w = 64 if ty == "Usize" else int(ty[1:])
    return (-(1 << w-1),(1 << w-1)-1,w) if ty[0] == "I" else (0,(1 << w)-1,w)


def fold(x, ty):
    lo, hi, w = limits(ty)
    return (x-lo) % (1 << w)+lo


def exact(x, ty):
    lo, hi, _ = limits(ty)
    return x if lo <= x <= hi else "overflow"


def quotient(a, b):
    q = abs(a)//abs(b)
    return q if (a < 0) == (b < 0) else -q


def expected(op, ty, args):
    a, b = (*args,None)[:2]
    lo, _, w = limits(ty)
    if op in ("neg","bitnot"):
        return exact(-a,ty) if op == "neg" else fold(~a,ty)
    if op in ("shl","shlwrap","shr"):
        if not 0 <= b < w:
            return "shift"
        return {"shl":lambda:exact(a*2**b,ty),"shlwrap":lambda:fold(a*2**b,ty),"shr":lambda:a//2**b}[op]()
    if op in ("div","rem"):
        if b == 0 or (lo < 0 and a == lo and b == -1):
            return "div_zero"
        q = quotient(a,b)
        return q if op == "div" else a-q*b
    plain = dict(add=a+b,sub=a-b,mul=a*b,bitand=a&b,bitor=a|b,bitxor=a^b)
    tests = dict(eq=a==b,ne=a!=b,lt=a<b,le=a<=b,gt=a>b,ge=a>=b)
    if op in tests:
        return tests[op]
    if op.endswith("wrap"):
        return fold(plain[op[:-4]],ty)
    return exact(plain[op],ty)


def scalar(program, fid, args, kind, answer):
    """Whether the row agrees with Python. None for a function outside this check."""
    f = program["fns"][fid]
    name = f["name"]["name"]
    values = [int(v[1]) for v in args]
    if name.startswith("cast"):
        rv = f["body"][0]["kind"]["Let"]["rv"]["Cast"]
        want = fold(values[0],rv["to"]) if rv["wrapping"] else exact(values[0],rv["to"])
        ty = rv["to"]
    elif name.startswith("const"):
        ty = f["ret"]["Int"]
        want = int(f["body"][0]["kind"]["Return"]["value"]["Const"]["Int"]["value"])
    else:
        ty = args[0][2]
        want = expected(name,ty,values)
    if isinstance(want,str):
        return kind == want and answer == f["body"][0]["site"]
    return kind == "return" and answer == ([1,want] if isinstance(want,bool) else [2,str(want),ty])


def measure(captures):
    """Case counts from the recorded Rust results."""
    names = {name[:-5] for name in captures if name.endswith(".json")}
    ran = {name for name in names if name+".runs" in captures}
    refused = names-ran
    check(set(captures) == {n+".json" for n in names} | {n+".runs" for n in ran} | {n+".refused" for n in refused},
          "missing or extra observations")
    check(all(n.startswith("no_") for n in refused) and not any(n.startswith("no_") for n in ran),
          "unexpected validation result")
    kinds, operators, types, ticks, checked = Counter(), Counter(), set(), 0, 0
    for name in sorted(names):
        raw = captures[name+".json"]
        program = json.loads(raw)
        check(raw == rust.canonical(program),"noncanonical Core")
        if name in refused:
            codes, _ = json.loads(captures[name+".refused"])
            check(codes,"missing diagnostic")
            continue
        for fid, limit, rows in json.loads(captures[name+".runs"]):
            for args, kind, answer, steps, issues in rows:
                check(not issues,"conformance report")
                kinds[kind] += 1
                ticks += steps
                if name.startswith(("int_","cast_")):
                    check(scalar(program,fid,args,kind,answer),f"{name}: Python disagrees at {args}")
                    checked += 1
                    key = program["fns"][fid]["name"]["name"].rstrip("0123456789")
                    operators[key] += 1
                    types.add((key,name.split("_")[1]))
    signed = sum(1 for key,_ in types if key == "neg")
    check(len(operators) == 24 and signed == 5 and len(types) == 23*11+5,"missing operator or integer type")
    return dict(programs=len(ran),refused=len(refused),runs=sum(kinds.values()),kinds=dict(kinds),ticks=ticks,
                scalar=checked,operators=dict(operators),files={k:digest(v) for k,v in captures.items()})


def disagree(folder):
    """Rows of a changed interpreter that Python rejects."""
    bad = 0
    for path in folder.glob("int_*.runs"):
        program = json.loads(path.with_suffix(".json").read_text())
        bad += sum(not scalar(program,fid,args,kind,answer)
                   for fid,_,rows in json.loads(path.read_text()) for args,kind,answer,_,_ in rows)
    return bad


def results(lines, stats, names):
    """Read the transcript of the Lean comparison."""
    check(lines[-1] == f"Matched {stats['runs']} executions.","different number of matches")
    seen, refused, totals = [], [], Counter()
    row = re.compile(r"(\S+) (\d+) returns (\d+) faults (\d+) limits (\d+) ticks (\d+) retired (\d+) returned (\d+) controls")
    for line in lines[:-1]:
        if m := row.fullmatch(line):
            seen.append(m[1])
            totals.update(dict(zip("returns faults limits ticks retired returned controls".split(),
                                   map(int,m.groups()[1:]))))
        else:
            check(re.fullmatch(r"\S+ refused by [E0-9 ]+, Lean alone: [a-z_ ]+",line),"unexpected line "+line)
            refused.append(line.split()[0])
    check(sorted(seen+refused) == names and len(seen) == stats["programs"],"missing program")
    check(totals["ticks"] == stats["ticks"] and totals["limits"] == stats["kinds"]["limit"]
          and totals["returns"] == stats["kinds"]["return"],"different totals")
    return dict(totals)


def generate(work):
    tree = work/"source"
    rust.prepare(tree)
    shutil.copyfile(ROOT/EXEC,tree/EXEC)
    examples = tree/"crates/makoto-interp/examples"
    shutil.rmtree(examples)
    examples.mkdir()
    shutil.copyfile(HERE/HARNESS,examples/HARNESS)
    env = dict(os.environ,CARGO_TARGET_DIR=str(tree/"target"))

    def run(output):
        output.mkdir(parents=True)
        subprocess.run(["cargo","run","-q","-j2","--locked","--offline","-p","makoto-interp",
                        "--example","data_full","--",str(output)],cwd=tree,env=env,check=True)

    run(work/"actual")
    for label,(path,old,new,cases) in RUNS.items():
        target = tree/path
        text = target.read_text()
        check(text.count(old) == 1,"mutation site changed: "+label)
        target.write_text(text.replace(old,new))
        everything = work/"scratch"/label
        run(everything)
        target.write_text(text)
        folder = work/"changed"/label
        folder.mkdir(parents=True)
        for case in cases.split():
            for ext in (".json",".runs"):
                shutil.copyfile(everything/(case+ext),folder/(case+ext))
        shutil.rmtree(everything)
        print("Ran changed interpreter",label,flush=True)
    swapped(work/"actual",work/"changed"/"SwappedArms")


def swapped(source, folder):
    """The recorded runs of `option_take` against Core with exchanged arms."""
    folder.mkdir(parents=True)
    program = json.loads((source/"option_take.json").read_text())
    body = next(f["body"] for f in program["fns"] if f["name"]["name"] == "act")
    first, second = body[0]["kind"]["Switch"]["arms"]
    first["body"], second["body"] = second["body"], first["body"]
    (folder/"option_take.json").write_bytes(rust.canonical(program))
    shutil.copyfile(source/"option_take.runs",folder/"option_take.runs")


def lean(tree, args, path=None):
    """Run Lean without turning lints into errors. Only real errors reject a control."""
    env = dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[*(path or []),tree])),LEAN_NUM_THREADS="1")
    return subprocess.run(["lean","-j1","-s131072","-M6800",*args],
                          cwd=(path or [tree])[0],env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)


def compare(tree, folder, label):
    r = lean(tree,["--run",VM,str(folder)])
    cases = sorted(p.stem for p in folder.glob("*.json"))
    found = re.search(r"(\S+) function (\d+): Rust (.+), Lean (.+)",r.stdout)
    check(r.returncode != 0 and found and found[1] in cases,f"accepted {label}\n{r.stdout[-1200:]}")
    return f"Comparison rejected {label} in {found[1]}: Rust {found[3]}, Lean {found[4]}"


def statement(text, theorem):
    """First and last line of one declaration, and the text up to its end."""
    begin = re.search(rf"^theorem {re.escape(theorem)}\b",text,re.M).start()
    end = text.find("\n\n",begin)
    check(end > begin,"unterminated theorem")
    return text[:begin].count("\n")+1, text[:end].count("\n")+1, text[:end+1]


def between(new, first, last):
    """Modules that have to be rebuilt to see a changed `first` in `last`."""
    affected = {first}
    for name in MODULES:
        if any(d in affected for d in machine.scalar.imports(new[name])):
            affected.add(name)
    wanted = machine.closure(new | {d:"" for text in new.values() for d in machine.scalar.imports(text)
                                    if d not in new},[last])
    return [name for name in MODULES if name in affected and name in wanted]


def reject(work, tree, new, label):
    first, old, changed, last, theorem = PROOFS[label]
    check(new[first].count(old) == 1,"mutation site changed: "+label)
    folder = work/"proofs"/label
    folder.mkdir(parents=True)
    altered = new | {first:new[first].replace(old,changed)}
    chain = between(new,first,last)
    check(chain[0] == first and chain[-1] == last,"wrong rebuild order")
    for name in chain[:-1]:
        (folder/(name+".lean")).write_text(altered[name])
        r = lean(tree,["-o",name+".olean",name+".lean"],[folder])
        check(r.returncode == 0,f"{label} failed early in {name}\n{r.stdout[-1800:]}")
    begin, end, text = statement(altered[last],theorem)
    space = SPACE+("Example" if last == "DataFullInstance" else "")
    (folder/(last+".lean")).write_text(text+"end "+space.rstrip(".")+"\n")
    r = lean(tree,[last+".lean"],[folder])
    errors = [int(x) for x in re.findall(re.escape(last)+r"\.lean:(\d+):\d+: error",r.stdout)]
    check(r.returncode != 0 and errors and all(begin <= x <= end for x in errors),
          f"{label} did not stop at {theorem}\n{r.stdout[-1800:]}")
    line = f"{theorem} rejected {label}"
    print(line,flush=True)
    return line


def validate(report, info, stats, changed):
    check(report["inputs"] == info,"different sources")
    check(report["coverage"] == stats,"different observations")
    check(report["changed"] == {k:digest(v) for k,v in changed.items()},"different changed observations")
    check(set(report["proof"]) == set(info["lean"]) | set(info["parents"]),"missing module replay")
    check(all("sorryAx" not in x and "error:" not in x for xs in report["proof"].values() for x in xs),
          "invalid checker output")
    check(re.fullmatch(r"Audited \d+ theorem declarations\.",report["audit"]),"assumption audit")
    names = sorted(n[:-5] for n in stats["files"] if n.endswith(".json"))
    totals = results(report["results"],stats,names)
    check(report["rejected"] == [f"{PROOFS[k][4]} rejected {k}" for k in PROOFS],"missing proof control")
    check([re.match(r"Comparison rejected (\S+) in ",x)[1] for x in report["compared"]] == [*RUNS,"SwappedArms"],
          "missing comparison control")
    print(f"{report['audit']} {stats['programs']} programs, {stats['runs']} matching runs, {stats['ticks']} ticks,"
          f" {totals['controls']} altered answers and inputs rejected.")
    print(f"{stats['scalar']} scalar runs also match Python. {stats['refused']} refused programs are not counted.")
    print(f"{len(PROOFS)} changed definitions and {len(report['compared'])} changed executions rejected.")


def tampered(folder):
    return {p.parent.name+"/"+p.name:p.read_bytes() for p in sorted((folder/"changed").glob("*/*"))}


def rerun(work, jobs, new, old, info):
    work.mkdir()
    generate(work)
    stats = measure(files(work/"actual"))
    for label in ("RoundToZero","LowestQuotient","ShiftBound","WideCast"):
        check(disagree(work/"changed"/label) > 0,"Python accepted "+label)
    tree = work/"lean"
    tree.mkdir()
    proof = {**machine.replay(tree,old,jobs),**machine.replay(tree,new,jobs)}
    audited = machine.execute(tree,["--stdin"],audit(new))
    check(len(audited) == 1,"unexpected audit output")
    print(*audited,flush=True)
    (tree/VM).write_bytes((HERE/VM).read_bytes())
    lines = machine.execute(tree,["--run",VM,str(work/"actual")])
    print(*lines,sep="\n",flush=True)
    compared = [compare(tree,work/"changed"/label,label) for label in [*RUNS,"SwappedArms"]]
    print(*compared,sep="\n",flush=True)
    rejected = [reject(work,tree,new,label) for label in PROOFS]
    report = dict(inputs=info,proof=proof,audit=audited[0],coverage=stats,results=lines,
                  changed={k:digest(v) for k,v in tampered(work).items()},compared=compared,rejected=rejected)
    validate(report,info,stats,tampered(work))
    check(inputs(sources(),parents(sources())) == info,"inputs changed during replay")
    raw = machine.scalar.canonical(report)
    (work/"report.json").write_bytes(raw)
    print(digest(raw),flush=True)
    check(digest(raw) == PIN,"different report")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--work",type=Path,help="new folder for a complete run")
    mode.add_argument("--archive",type=Path,help="folder of an earlier complete run")
    parser.add_argument("--jobs",type=int,default=2,choices=(1,2))
    args = parser.parse_args()
    new = sources()
    old = parents(new)
    info = inputs(new,old)
    if args.archive:
        folder = args.archive.resolve()
        raw = (folder/"report.json").read_bytes()
        check(digest(raw) == PIN,"wrong report digest")
        validate(json.loads(raw),info,measure(files(folder/"actual")),tampered(folder))
        print("No Rust or Lean execution.")
        return
    rerun(args.work.resolve(),args.jobs,new,old,info)


if __name__ == "__main__":
    main()
