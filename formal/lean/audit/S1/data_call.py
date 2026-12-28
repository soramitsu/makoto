"""Replay the proofs about calls and compare them with the Rust validator and interpreter."""
import argparse
from collections import Counter
from dataclasses import dataclass
from graphlib import TopologicalSorter
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from functools import lru_cache

import data_static as static

full, control, rust, machine = static.full, static.control, static.rust, static.machine
check, digest = static.check, static.digest
HERE, ROOT = static.HERE, static.ROOT
HEAP = ("Heap","HeapRecords","HeapEval","HeapProof")   # the published operations on lists
VALIDATOR = static.VALIDATOR
PRELUDE = "formal/lean/Makoto/Prelude.lean"      # part of the Ukehi sources


@dataclass(frozen=True)
class Packet:
    """One set of modules with its programs and controls."""
    controls: str
    modules: tuple
    before: tuple        # the packets whose modules these import
    vm: str
    family: str          # the arguments that the harness generates
    batches: int
    proofs: dict         # a changed definition or statement, and the first theorem to fail
    runs: dict           # a changed validator, and the directed programs that it then accepts
    observations: dict   # a changed record of a directed program
    ours: dict           # functions that Lean alone accepts, with the Rust diagnostic
    together: dict       # programs refused only as a whole
    pin: str
    harness: str = "data_call.rs"
    goals: str = ""      # a second harness, which records the goals of Ukehi
    older: object = dict # further modules that these import


FAMILIES = ("values", "loans", "slices", "vectors")
PLANNER = HERE / "data_cases"


@lru_cache(maxsize=1)
def build():
    folder = tempfile.TemporaryDirectory(prefix="s1-data-")
    subprocess.run(["sh", PLANNER / "build.sh", folder.name], check=True)
    return folder


def native(mode, family, label=None, data=None):
    driver = os.environ.get("S1_DATA_DRIVER") or Path(build().name) / "target/debug/s1_data_cases"
    args = [driver, mode, family, PLANNER / "plans.json"]
    with tempfile.TemporaryDirectory(prefix="s1-input-") as tmp:
        if data is not None:
            path = Path(tmp) / "input"
            path.write_bytes(data)
            args.extend([label, path])
        proc = subprocess.run(args, capture_output=True)
    if proc.returncode:
        raise ValueError(f"{family} {mode} {label or ''} failed: {proc.stderr[-1200:]!r}")
    return proc.stdout


def packet_for(family):
    """Prepare only the chain of comparison packets needed for this replay."""
    before = ()
    for key in FAMILIES:
        cfg = json.loads(native("plan", key))
        extra = dict
        if key in ("slices", "vectors"):
            import data_goal as goal
            extra = lambda: {**goal.parents(), **goal.sources()}
        packet = Packet(before=before, older=extra, **cfg)
        check(packet.family == key and control_digest(packet) == packet.controls, "changed controls for "+key)
        if key == family:
            return packet
        before += (packet,)
    raise ValueError("unknown comparison family")


def sources(packet):
    return {name:(HERE/(name+".lean")).read_text() for name in packet.modules}


def parents(packet):
    """The older modules that the new ones and the comparison import."""
    new, mine = sources(packet), static.sources()
    old = {**{name:(HERE/(name+".lean")).read_text() for name in HEAP},**packet.older(),**static.parents(),**mine}
    for older in packet.before:
        old.update(sources(older))
    used = machine.closure({**old,**new},[*new,*machine.scalar.imports((HERE/packet.vm).read_text())])
    return {name:text for name,text in used.items() if name not in new}


theorems = static.qualified


def audit(new):
    leaves = set(new)-{d for text in new.values() for d in machine.scalar.imports(text)}
    proofs = [name for name,text in new.items() if re.search(r"^theorem ",text,re.M)]
    return machine.scalar.verified.theorem_audit(proofs,theorems(new),sorted(leaves))


def harnesses(packet):
    """The harness and the files that it includes."""
    text = (HERE/packet.harness).read_text()
    return [packet.harness,*re.findall(r'#\[path = "(\S+)"\]',text),*([packet.goals] if packet.goals else [])]


def production(packet):
    """The manifests, and the sources of the crates that the harness links.
    The front end is a development dependency of the interpreter."""
    linked = ("base","core","validate","interp")
    extra = [ROOT/PRELUDE,*(ROOT/"crates/ukehi/src").rglob("*.rs")] if packet.goals else []
    for name in harnesses(packet):
        used = set(re.findall(r"\bmakoto_(\w+)",(HERE/name).read_text()))
        check(used <= set(linked),f"{name} uses {used}")
    folders = tuple(f"crates/makoto-{name}/" for name in linked)
    used = {path:value for path,value in control.production().items()
            if path.endswith(("Cargo.toml","Cargo.lock")) or path.startswith(folders)}
    return used | {str(p.relative_to(ROOT)):digest(p.read_bytes()) for p in sorted(extra)}


def control_digest(packet):
    controls = [packet.family,packet.batches,packet.proofs,packet.runs,sorted(packet.observations),packet.ours,packet.together]
    return digest(json.dumps(controls,sort_keys=True).encode())


def inputs(packet, new, old):
    return dict(lean=machine.digests(new),parents=machine.digests(old),audit=digest(audit(new).encode()),
                exercise=digest((HERE/packet.vm).read_bytes()),harness={name:digest((HERE/name).read_bytes()) for name in harnesses(packet)},
                rust=production(packet),controls=control_digest(packet))


def first_user(program):
    """Builtins come first and have no body."""
    return next(i for i,f in enumerate(program["fns"]) if f["body"] is not None)


def measure(captures):
    """What the generated programs contain, and what Rust answered."""
    names = {name.rsplit(".",1)[0] for name in captures}
    goals = {n for n in names if n+".duty" in captures}
    check(set(captures) == {n+ext for n in names for ext in (".json",".seen")} | {n+".duty" for n in goals},
          "missing or extra observations")
    check(goals in (set(),{n for n in names if n.endswith(".accepted")}),"missing goals")
    groups, functions, codes, kinds, forms, together, alone = Counter(), Counter(), Counter(), Counter(), Counter(), {}, {}
    for name in sorted(names):
        base, side = name.split(".")
        raw = captures[name+".json"]
        program = json.loads(raw)
        check(raw == rust.canonical(program),"noncanonical Core")
        seen = json.loads(captures[name+".seen"])
        rows, answers, expected = 0, Counter(), first_user(program)
        verdicts = Counter()
        for first, depth, parts, inputs_, result in seen:
            check(first == expected,"different functions")
            expected = first+len(parts)
            groups[side] += 1
            rows += len(inputs_)
            for part in parts:
                verdicts["refused" if part else "accepted"] += 1
                check(all(re.fullmatch(r"E0\d{3}",x) for x in part),"missing diagnostic")
            if side == "refused":
                check(result and all(re.fullmatch(r"E0\d{3}",x) for x in result),"missing diagnostic")
                codes.update(result)
                if not any(parts):
                    together[base] = " ".join(result)
            else:
                check(side == "accepted" and not any(parts) and len(result) == len(inputs_),"missing run")
                answers.update(kind for kind,*_ in result)
            for fid in range(first,expected):
                for form, data in static.walk(program["fns"][fid]["body"]):
                    if form == "Call":
                        forms["calls"] += 1
                        forms["calls to itself"] += data["callee"]["Fn"] == fid
                        for arg in data["args"]:
                            mode, what = next(iter(arg.items()))
                            forms[mode+" arguments"] += 1
                            forms[mode+" places"] += mode != "Value" and bool(what["proj"])
        # Heap operations that the program uses come after its own functions.
        check(all(f["body"] is None and f["intrinsic"] for f in program["fns"][expected:]),"different functions")
        functions.update(verdicts)
        kinds.update(answers)
        alone[name] = dict(groups=len(seen),functions=dict(verdicts),rows=rows,answers=dict(answers))
    goals = [json.loads(captures[n+".duty"]) for n in sorted(goals)]
    made = [g for g in goals if isinstance(g,list)]
    return dict(groups=dict(groups),functions=dict(functions),codes=dict(codes),answers=dict(kinds),forms=dict(+forms),
                goals=[len(made),sum(map(len,made)),len(goals)-len(made)],together=together,batches=alone,files={k:digest(v) for k,v in captures.items()})


COUNTS = r"(\d+) returns (\d+) faults (\d+) limits (\d+) invalid (\d+) unmet"


def read(lines):
    """The functions that one side alone accepts, and the accepted groups with
    an ill-formed run."""
    ours, theirs, broken = {}, {}, {}
    for line in lines:
        if m := re.fullmatch(r"(\S+)\.\S+ function (\d+) accepted by (Lean|Rust) only: ([E0-9 ]*)",line):
            (ours if m[3] == "Lean" else theirs)[m[1]+":"+m[2]] = m[4]
        elif m := re.fullmatch(rf"(\S+)\.accepted group (\d+) accepted by Rust: {COUNTS} (\d+) internal",line):
            broken[m[1]+":"+m[2]] = [int(m[6]),int(m[8])]
        else:
            check(" only" not in line and " by Rust" not in line,"unexpected line "+line)
    return ours, theirs, broken


def results(lines, stats):
    """Check the totals of a transcript, batch by batch."""
    check(lines[-1] == "Finished.","incomplete transcript")
    ours, theirs, _ = read(lines[:-1])
    names, totals = [], Counter()
    for line in lines[:-1]:
        m = re.fullmatch(rf"(\S+)\.(accepted|refused): (\d+) groups, (\d+) functions, (\d+) accepted by Lean, {COUNTS}",line)
        if not m:
            continue
        name, side = m[1]+"."+m[2], m[2]
        groups, functions, yes, returns, faults, limits, invalid, unmet = map(int,m.groups()[2:])
        batch = stats["batches"][name]
        names.append(name)
        odd = sum(k.split(":")[0] == m[1] for k in ours) if side == "refused" else 0
        less = sum(k.split(":")[0] == m[1] for k in theirs) if side == "accepted" else 0
        check(groups == batch["groups"] and functions == sum(batch["functions"].values()),"missing function in "+name)
        check(yes == batch["functions"].get("accepted",0)+odd-less,"different verdicts in "+name)
        check(returns+faults+limits+invalid == batch["rows"],"missing run in "+name)
        totals.update({side+" runs":batch["rows"],side+" invalid":invalid,side+" unmet":unmet})
        if side == "accepted" and not invalid:
            seen = Counter(batch["answers"])
            stops = seen["limit"]+seen["depth"]
            check([returns,limits,faults] == [seen["return"],stops,seen.total()-seen["return"]-stops],"different answers in "+name)
        check(side == "refused" or invalid <= unmet,"unexplained ill-formed run in "+name)
    check(names == sorted(stats["batches"]),"missing batch")
    return dict(totals)


def generate(packet, work):
    tree = work/"source"
    rust.prepare(tree)
    shutil.copyfile(ROOT/rust.EXEC,tree/rust.EXEC)
    examples = tree/"crates/makoto-interp/examples"
    shutil.rmtree(examples)
    examples.mkdir()
    for name in harnesses(packet):
        shutil.copyfile(HERE/name,examples/name)
    if packet.goals:
        (tree/"crates/ukehi/examples").mkdir()
        (tree/PRELUDE).parent.mkdir(parents=True)
        shutil.copyfile(ROOT/PRELUDE,tree/PRELUDE)
    env = dict(os.environ,CARGO_TARGET_DIR=str(tree/"target"))

    def run(output, batches):
        output.mkdir(parents=True)
        subprocess.run(["cargo","run","-q","-j1","--locked","--offline","-p","makoto-interp","--example",packet.harness[:-3],
                        "--",str(output),packet.family,str(batches)],cwd=tree,env=env,check=True)

    run(work/"generated",packet.batches)
    if packet.goals:
        shutil.move(examples/packet.goals,tree/"crates/ukehi/examples/")
        subprocess.run(["cargo","run","-q","-j1","--locked","--offline","-p","ukehi","--example",packet.goals[:-3],
                        "--",str(work/"generated")],cwd=tree,env=env,check=True)
    target = tree/VALIDATOR
    text = target.read_text()
    before = {p.name for p in (work/"generated").glob("case_*.accepted.seen")}
    for label,(_,_,cases) in packet.runs.items():
        target.write_bytes(native("validator",packet.family,label,text.encode()))
        everything = work/"scratch"/label
        run(everything,0)
        target.write_text(text)
        after = {p.name for p in everything.glob("case_*.accepted.seen")}
        check(after-before == {f"case_{x}.accepted.seen" for x in cases},f"{label} accepts {sorted(after-before)}")
        folder = work/"changed"/label
        folder.mkdir(parents=True)
        for case in cases:
            for ext in (".json",".seen"):
                shutil.copyfile(everything/f"case_{case}.accepted{ext}",folder/f"case_{case}.accepted{ext}")
        shutil.rmtree(everything)
        print("Ran changed validator",label,flush=True)
    for label,(case,*_) in packet.observations.items():
        name = f"case_{case}.accepted"
        parts = [".json",".seen",*([".duty"] if packet.goals else [])]
        records = [json.loads((work/"generated"/(name+ext)).read_bytes()) for ext in parts]
        program, *seen = json.loads(native("record",packet.family,label,rust.canonical(records)))
        folder = work/"changed"/label
        folder.mkdir()
        (folder/(name+".json")).write_bytes(rust.canonical(program))
        for ext,data in zip(parts[1:],seen):
            (folder/(name+ext)).write_text(json.dumps(data,separators=(",",":")))


def exercise(packet, tree, folder):
    return machine.execute(tree,["--run",packet.vm,str(folder)])


def contrast(packet, work, tree):
    """Changed validators and changed observations must be noticed."""
    lines = []
    for label,(_,_,cases) in packet.runs.items():
        ours, theirs, broken = read(exercise(packet,tree,work/"changed"/label)[:-1])
        check(not ours and {k.split(":")[0] for k in theirs} == {f"case_{x}" for x in cases},"unnoticed validator "+label)
        ill = sorted(k.split(":")[0] for k,v in broken.items() if v[0])
        check(ill,"no ill-formed run with "+label)
        lines.append(f"Changed validator {label}: Rust alone accepts {len(theirs)} functions."
                     f" Ill-formed runs in {', '.join(ill)}.")
    for label,(case,*_) in packet.observations.items():
        r = full.lean(tree,["--run",packet.vm,str(work/"changed"/label)])
        found = re.search(rf"case_{case}\S* ((group \d+ row \d+: Rust|Ukehi emits) .+, Lean .+|has another record)",r.stdout)
        check(r.returncode != 0 and found,"accepted changed "+label+r.stdout[-900:])
        lines.append(f"Comparison rejected {label}: {found[0]}")
    return lines


def between(texts, first, last):
    """The modules that see a changed `first`, up to `last`, in import order."""
    needs = {name:[d for d in machine.scalar.imports(text) if d in texts] for name,text in texts.items()}
    order = list(TopologicalSorter(needs).static_order())
    affected = {first}
    for name in order:
        if any(d in affected for d in needs[name]):
            affected.add(name)
    wanted = machine.closure(texts,[last])
    return [name for name in order if name in affected and name in wanted]


def reject(packet, work, tree, texts, label):
    first, _, _, last, theorem = packet.proofs[label]
    folder = work/"proofs"/label
    folder.mkdir(parents=True)
    altered = texts | {first:native("proof",packet.family,label,texts[first].encode()).decode()}
    chain = between(texts,first,last)
    check(chain[0] == first and chain[-1] == last,"wrong rebuild order")
    for name in chain[:-1]:
        (folder/(name+".lean")).write_text(altered[name])
        r = full.lean(tree,["-o",name+".olean",name+".lean"],[folder])
        check(r.returncode == 0,f"{label} failed early in {name}\n{r.stdout[-1800:]}")
    bounds, text = native("candidate",packet.family,label,altered[last].encode()).split(b"\n",1)
    begin, end = map(int,bounds.split())
    (folder/(last+".lean")).write_bytes(text)
    r = full.lean(tree,[last+".lean"],[folder])
    errors = [int(x) for x in re.findall(re.escape(last)+r"\.lean:(\d+):\d+: error",r.stdout)]
    check(r.returncode != 0 and errors and all(begin <= x <= end for x in errors),
          f"{label} did not stop at {theorem}\n{r.stdout[-1800:]}")
    line = f"{theorem} rejected {label}"
    print(line,flush=True)
    return line


def validate(packet, report, info, captures, changed):
    stats = measure(captures)
    check(report["inputs"] == info,"different sources")
    check(report["coverage"] == stats,"different observations")
    check(report["changed"] == {k:digest(v) for k,v in changed.items()},"different changed observations")
    check(set(report["proof"]) == set(info["lean"]) | set(info["parents"]),"missing module replay")
    check(all("sorryAx" not in x and "error:" not in x for xs in report["proof"].values() for x in xs),
          "invalid checker output")
    check(re.fullmatch(r"Audited \d+ theorem declarations\.",report["audit"]),"assumption audit")
    totals = results(report["results"],stats)
    if packet.goals:
        programs, goals, refused = stats["goals"]
        check(f"The {goals} goals of {programs} programs agree, and Ukehi refuses {refused}." in report["results"],"different goals")
        print(f"The obligations of all calls are the {goals} `disjoint` goals that Ukehi emits for {programs} programs."
              + f" Ukehi refuses {refused} other programs."*(refused > 0))
    ours, theirs, broken = read(report["results"][:-1])
    check({k.split(":")[0]:v for k,v in ours.items()} == packet.ours and not theirs and not broken,"different verdicts")
    check(stats["together"] == packet.together,"different programs refused as a whole")
    internal = stats["answers"].get("internal",0)
    check(internal <= totals["accepted unmet"],"internal error of an accepted program")
    check(report["rejected"] == [f"{x[4]} rejected {k}" for k,x in packet.proofs.items()],"missing proof control")
    check([re.match(r"(?:Changed validator|Comparison rejected) (\w+):",x)[1] for x in report["compared"]]
          == [*packet.runs,*packet.observations],"missing comparison control")
    print(report["audit"])
    print(f"Programs: Rust accepts {stats['groups']['accepted']} and refuses {stats['groups']['refused']}."
          f" All {totals['accepted runs']-totals['accepted invalid']} well-formed runs of accepted programs match.")
    print(f"Functions beside bare signatures: Rust accepts {stats['functions']['accepted']} and refuses"
          f" {stats['functions']['refused']}. Lean accepts {len(ours)} more and refuses none of the accepted ones.")
    if totals["accepted unmet"]:
        print(f"{totals['accepted unmet']} of these runs reach a call whose obligation does not hold."
              f" {totals['accepted invalid']} of them are ill-formed, and Rust reports an internal error in {internal}.")
    print(f"{totals['refused invalid']} of {totals['refused runs']} runs of refused programs are ill-formed.")
    print(f"{len(packet.proofs)} changed definitions, {len(packet.runs)} changed validators"
          f" and {len(packet.observations)} changed observations rejected.")


def tampered(folder):
    return {p.parent.name+"/"+p.name:p.read_bytes() for p in sorted((folder/"changed").glob("*/*"))}


def rerun(packet, work, jobs, new, old, info):
    work.mkdir()
    generate(packet,work)
    captures = full.files(work/"generated")
    stats = measure(captures)
    tree = work/"lean"
    tree.mkdir()
    proof = {**machine.replay(tree,old,jobs),**machine.replay(tree,new,jobs)}
    audited = machine.execute(tree,["--stdin"],audit(new))
    check(len(audited) == 1,"unexpected audit output")
    print(*audited,flush=True)
    (tree/packet.vm).write_bytes((HERE/packet.vm).read_bytes())
    lines = exercise(packet,tree,work/"generated")
    print(*(x for x in lines if " only" in x),sep="\n",flush=True)
    compared = contrast(packet,work,tree)
    print(*compared,sep="\n",flush=True)
    rejected = [reject(packet,work,tree,old | new,label) for label in packet.proofs]
    report = dict(inputs=info,proof=proof,audit=audited[0],coverage=stats,results=lines,
                  changed={k:digest(v) for k,v in tampered(work).items()},compared=compared,rejected=rejected)
    raw = machine.scalar.canonical(report)
    (work/"report.json").write_bytes(raw)
    validate(packet,report,info,captures,tampered(work))
    check(inputs(packet,sources(packet),parents(packet)) == info,"inputs changed during replay")
    print(digest(raw),flush=True)
    check(digest(raw) == packet.pin,"different report")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--family",choices=FAMILIES,default="values")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--work",type=Path,help="new folder for a complete run")
    mode.add_argument("--archive",type=Path,help="folder of an earlier complete run")
    parser.add_argument("--jobs",type=int,default=2,choices=(1,2))
    args = parser.parse_args()
    packet = packet_for(args.family)
    new, old = sources(packet), parents(packet)
    info = inputs(packet,new,old)
    if args.archive:
        folder = args.archive.resolve()
        raw = (folder/"report.json").read_bytes()
        check(digest(raw) == packet.pin,"wrong report digest")
        validate(packet,json.loads(raw),info,full.files(folder/"generated"),tampered(folder))
        print("No Rust or Lean execution.")
        return
    rerun(packet,args.work.resolve(),args.jobs,new,old,info)


if __name__ == "__main__":
    main()
