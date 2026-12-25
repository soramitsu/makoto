"""Replay the static preservation proof and compare its checker with the Rust validator."""
import argparse
from collections import Counter
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

import data_full as full

control, rust, machine, check, digest = full.control, full.rust, full.machine, full.check, full.digest
HERE, ROOT = full.HERE, full.ROOT
MODULES = ["DataStatic"+name for name in "Type Place Check Edit Model Ops Step Flow Run Instance".split()]
VM, HARNESS = "DataStaticVM.lean", "data_static.rs"
CHECK, STEP, FLOW, RUN, INSTANCE = ("DataStatic"+name for name in "Check Step Flow Run Instance".split())
MODEL, OPS = "DataStaticModel", "DataStaticOps"
VALIDATOR = "crates/makoto-validate/src/validate.rs"
SPACE = "Makoto.S1.Raw.Full.Static."
PIN = "4d08224aca603cc52c230fadf6e67ce62df1371844cfb1d1329f8a93b8909301"


def sources():
    return {name:(HERE/(name+".lean")).read_text() for name in MODULES}


def parents():
    """The modules of the data semantics and everything below them."""
    middle = full.sources()
    return {**full.parents(middle),**middle}


def qualified(new):
    """The full names of all public theorems, read from the sources."""
    result = []
    for text in new.values():
        spaces = []
        for line in text.splitlines():
            if m := re.match(r"namespace (\S+)",line):
                spaces.append(m[1])
            elif spaces and line == "end "+spaces[-1]:
                spaces.pop()
            elif m := re.match(r"(?:@\[\S+\] )?theorem (\S+)",line):
                result.append(".".join([*spaces,m[1]]))
        check(not spaces,"open namespace")
    return result


def theorems(new):
    result = []
    for name, text in new.items():
        space = SPACE+("Example." if name == INSTANCE else "")
        result.extend(space+key for key in re.findall(r"^theorem (\S+)",text,re.M))
    return result


def audit(new):
    return machine.scalar.verified.theorem_audit(MODULES,theorems(new),[INSTANCE])


# Two rules that compare places by their spelling, as the validator once did.
FACTS = ("!covers q.proj e.1.proj","!decide (q.proj <+: e.1.proj)")
HOLES = ("!(covers h.1.proj q.proj && decide (deep h.1.proj < deep q.proj))",
         "!(decide (h.1.proj <+: q.proj) && decide (deep h.1.proj < deep q.proj))")

# A changed definition or statement, and the theorem that must be the first to fail.
PROOFS = {
    "SpelledFacts": (CHECK,*FACTS,MODEL,"clobbered"),
    "SpelledHoles": (CHECK,*HOLES,MODEL,"known"),
    "SpelledOverlap": (CHECK,"(!covers a.proj b.proj && !covers b.proj a.proj)",
                       "(!decide (a.proj <+: b.proj) && !decide (b.proj <+: a.proj))",MODEL,"writeModels"),
    "OldIndex": (CHECK,"!mentions l [e.1] && !mentions l e.2.1.proj }","true }",MODEL,"forgotten"),
    "EitherWhole": (CHECK,"List.zipWith (· && ·) a.whole b.whole","List.zipWith (· || ·) a.whole b.whole",MODEL,"mergeLeft"),
    "BothMaybe": (CHECK,"List.zipWith (· || ·) a.maybe b.maybe","List.zipWith (· && ·) a.maybe b.maybe",MODEL,"mergeLeft"),
    "OneSide": (CHECK,"((a.holes ++ b.holes).filter","(a.holes.filter",MODEL,"kept"),
    "OneMark": (CHECK," && b.holes.contains (h.1,true)","",MODEL,"kept"),
    "OneCheck": (CHECK,"facts := a.facts.filter b.facts.contains","facts := a.facts",MODEL,"mergeLeft"),
    "OldMark": (CHECK,"(h.1,h.2 && (plain || apart h.1 q))","(h.1,h.2)",MODEL,"filled'"),
    "LostHole": (CHECK,"(bare || apart h.1 q))) ++ [(q,bare)] }","(bare || apart h.1 q))) }",MODEL,"emptied"),
    "SureCollapse": (CHECK,"some h => st.set l false !h.2","some _ => st.set l false false",MODEL,"collapseModels"),
    "OtherVariant": (CHECK,".Variant k => st.facts.contains (⟨root,pre⟩,k)",
                     ".Variant _ => st.facts.any fun e => e.1 == ⟨root,pre⟩",MODEL,"known"),
    "KeptSource": (CHECK,"return (d.ty,← st.set l false false)","return (d.ty,st)",OPS,"operandOk"),
    "CopiedBox": (CHECK,"guard (st.ready ⟨l,[]⟩ && copies p d.ty)","guard (st.ready ⟨l,[]⟩)",OPS,"operandOk"),
    "AnySign": (CHECK,"guard (Data.signed (← whichInt t))","guard (whichInt t).isSome",OPS,"rvalueOk"),
    "LiveBinder": (CHECK,"(st.may l = false ∨ plain p t) ∧ !sliced p t)","!sliced p t)",
                   STEP,"entered'"),
    "Overwrite": (CHECK,"(u.holes.contains (q,true) ∨ plain p t)","True",STEP,"atomicOk"),
    "DoubleDrop": (CHECK,"guard (st.ready q ∧ !copies p t ∧ !linear p 64 t)",
                   "guard (st.isWhole q.localId ∧ !copies p t ∧ !linear p 64 t)",STEP,"atomicOk"),
    "LongArray": (CHECK,"index := (z,q,n) :: st.index}","index := (z,q,n.map (·+1)) :: st.index}",STEP,"noted"),
    "FreeRange": (CHECK,"    guard (st.proves q.localId base (.Range lo hi) n)\n","",MODEL,"windowed"),
    "OwnedRange": (CHECK,"deep q.proj + if elems && solo q.proj then 1 else 0","deep q.proj + if elems then 1 else 0","DataStaticEdit","spans"),
    "ShortBinding": (CHECK,"guard (bs.length = ts.length)","guard (bs.length ≤ ts.length)",STEP,"arrives"),
    "MissingArm": (CHECK,"tidy p t ps && (ps.any wild || covered p t ps)","tidy p t ps",STEP,"exhausts"),
    "OnePass": (CHECK,"if next = pre then some r else settle pass n next","some r",FLOW,"settled"),
    "LostBreak": (CHECK,"u :: here true b.exits","[u]",FLOW,"looped"),
    "LostContinue": (CHECK,"b.next.toList ++ here false b.exits","b.next.toList",FLOW,"looped"),
    "OpenReturn": (CHECK,"!st.may l || plain p d.ty","!st.may l || !st.isWhole l || plain p d.ty",FLOW,"finished"),
    "FirstArm": (CHECK,"return ⟨meet (all.filterMap (·.next)),all.flatMap (·.exits)⟩",
                 "return ⟨(all.filterMap (·.next)).head?,all.flatMap (·.exits)⟩",FLOW,"statement"),
    "NoOverflow": (RUN,"""z t why) :
    (why = .limit ∧ spent machine b z = true) ∨
      why ∈ [Fault.bounds,.overflow,""","""z t why) :
    (why = .limit ∧ spent machine b z = true) ∨
      why ∈ [Fault.bounds,""",RUN,"neverInvalid"),
    "LostArgument": (RUN,"(out.value.owners ++ out.memory.retired).Perm (args.flatMap Value.owners) ∧",
                     "out.memory.retired.Perm (args.flatMap Value.owners) ∧",RUN,"fromBytes"),
    "NoRefill": (INSTANCE,"at' 6 (.Assign field (.Move 3)),","at' 6 (.Drop ⟨3,[]⟩),",INSTANCE,"refillFlows"),
    "NoBranchDrop": (INSTANCE,"[at' 1 (.If (.Copy 1) once []),at' 3","[at' 1 (.If (.Copy 1) [] []),at' 3",
                     INSTANCE,"twiceRefused"),
}

# A changed validator, and the directed programs that it then accepts. The first
# change restores the defect that this comparison found.
GAP = "SpelledPaths"
ALIASES = ["alias_box","alias_dropped","alias_read","alias_write"]
RUNS = {
    GAP: ("    a.local == b.local && a.proj.len() <= b.proj.len() && !a.proj.iter().zip(&b.proj).any(|(x, y)| apart(x, y))\n",
          "    let _ = apart;\n    is_prefix(a, b)\n",ALIASES),
    "OneSide": ("for h in self.holes.iter().chain(&o.holes) {","for h in self.holes.iter() {",["hole_other"]),
    "KeptFacts": ("        self.variants.retain(|(p, _)| !hit(p));\n","",
                  ["alias_box","alias_read","alias_same","alias_write"]),
    "OpenReturn": ("""if st.maybe(l) && self.owning(&d.ty) {
                        let n = self.lname(l);
                        let what""","""if false && st.maybe(l) && self.owning(&d.ty) {
                        let n = self.lname(l);
                        let what""",["loop_consumes","loop_leaks"]),
    "OnePass": ("                    if next == pre {\n","                    if next == pre || true {\n",["loop_again"]),
}

# The reasons for which Lean alone refuses, and the differences that are left.
CHECKED, DROPPED, DEEP = "no variant check in force", "a part that may have been dropped", "a type deeper than 64"
RUST_ONLY = {"case_recursive_type":DEEP}
LEAN_ONLY = {"case_no_measure":"E0918","case_second_let":"E0904"}


def production():
    """The manifests, and the sources of the crates that the harnesses link.
    The front end is a development dependency of the interpreter."""
    linked = ("base","core","validate","interp")
    for name in (HARNESS,full.HARNESS):
        used = set(re.findall(r"\bmakoto_(\w+)",(HERE/name).read_text()))
        check(used <= set(linked),f"{name} uses {used}")
    folders = tuple(f"crates/makoto-{name}/" for name in linked)
    return {path:value for path,value in control.production().items()
            if path.endswith(("Cargo.toml","Cargo.lock")) or path.startswith(folders)}


def inputs(new, old):
    return dict(lean=machine.digests(new),parents=machine.digests(old),audit=digest(audit(new).encode()),
                exercise=digest((HERE/VM).read_bytes()),
                harness={name:digest((HERE/name).read_bytes()) for name in (HARNESS,full.HARNESS)},
                rust=production(),
                controls=digest(json.dumps([PROOFS,RUNS],sort_keys=True).encode()))


def walk(block):
    """Every statement kind of a block, with its data."""
    for x in block:
        kind = x["kind"]
        name, data = (kind,None) if isinstance(kind,str) else next(iter(kind.items()))
        yield name,data
        if name == "If":
            yield from walk(data["then_block"])
            yield from walk(data["else_block"])
        elif name == "Switch":
            for arm in data["arms"]:
                yield from walk(arm["body"])
        elif name == "While":
            yield from walk(data["head"])
            yield from walk(data["body"])


def measure(captures):
    """What the generated programs contain, and what Rust answered."""
    names = {name.rsplit(".",1)[0] for name in captures}
    check(set(captures) == {n+ext for n in names for ext in (".json",".seen")},"missing or extra observations")
    sides, codes, kinds, forms, alone = Counter(), Counter(), Counter(), Counter(), {}
    for name in sorted(names):
        base, side = name.split(".")
        raw = captures[name+".json"]
        program = json.loads(raw)
        check(raw == rust.canonical(program),"noncanonical Core")
        rows, seen = json.loads(captures[name+".seen"])
        bodies = [i for i,f in enumerate(program["fns"]) if f["body"] is not None]
        check(bodies == [fid for fid,_ in seen],"different functions")
        answers = Counter()
        for fid, result in seen:
            sides[side] += 1
            for form, data in walk(program["fns"][fid]["body"]):
                forms[form] += 1
                part = data and form in ("Assign","Drop") and data["place"]["proj"]
                forms[form+" of a part"] += bool(part)
            if side == "refused":
                check(result and all(re.fullmatch(r"E0\d{3}",x) for x in result),"missing diagnostic")
                codes.update(result)
            else:
                check(side == "accepted" and len(result) == len(rows),"missing run")
                answers.update(kind for kind,_,_ in result)
        kinds.update(answers)
        alone[name] = dict(functions=len(seen),rows=len(rows),answers=dict(answers))
    return dict(functions=dict(sides),codes=dict(codes),answers=dict(kinds),statements=dict(+forms),
                batches=alone,files={k:digest(v) for k,v in captures.items()})


COUNTS = r"(\d+) returns (\d+) faults (\d+) limits (\d+) invalid"


def disagreements(lines):
    """The functions that one side alone accepts."""
    ours, theirs = {}, {}
    for line in lines:
        if m := re.fullmatch(rf"(\S+)\.accepted function (\d+) accepted by Rust only \((.+)\), {COUNTS} (\d+) internal",line):
            theirs[m[1]+":"+m[2]] = dict(reason=m[3],invalid=int(m[7]),internal=int(m[8]))
        elif m := re.fullmatch(rf"(\S+)\.refused function (\d+) accepted by Lean only, {COUNTS}, Rust ([E0-9 ]+)",line):
            ours[m[1]+":"+m[2]] = dict(codes=m[7],invalid=int(m[6]))
        else:
            check(" only" not in line,"unexpected line "+line)
    return ours, theirs


def results(lines, stats, runs=True):
    """Read a transcript of the generated programs and check its totals."""
    check(lines[-1] == "Finished.","incomplete transcript")
    ours, theirs = disagreements(lines)
    names, totals = [], Counter()
    for line in lines[:-1]:
        m = re.fullmatch(rf"(\S+) (accepted|refused) by Rust: (\d+) functions, (\d+) accepted by Lean, {COUNTS}",line)
        if not m:
            check(" only" in line,"unexpected line "+line)
            continue
        name, side, functions, agreed, *counts = m.groups()
        returns, faults, limits, invalid = map(int,counts)
        batch = stats["batches"][name]
        names.append(name)
        base = name.split(".")[0]+":"
        odd = [v for k,v in (theirs if side == "accepted" else ours).items() if k.startswith(base)]
        yes = int(functions)-len(odd) if side == "accepted" else len(odd)
        check(int(functions) == batch["functions"] and int(agreed) == yes,"different verdicts in "+name)
        check(returns+faults+limits+invalid == (batch["rows"]*batch["functions"] if runs else 0),"missing run in "+name)
        totals.update({side+" runs":returns+faults+limits+invalid,side+" invalid":invalid})
        if side == "accepted" and runs:
            check(invalid == sum(x["invalid"] for x in odd),"ill-formed run of an accepted program")
            seen = batch["answers"]
            wild = invalid-seen.get("internal",0)
            gaps = [seen.get("return",0)-returns,seen.get("limit",0)-limits,
                    sum(v for k,v in seen.items() if k not in ("return","limit","internal"))-faults]
            check(min(gaps) >= 0 and sum(gaps) == wild,"different answers in "+name)
    check(names == sorted(stats["batches"]),"missing batch")
    return dict(totals)


def expected(lines, stats):
    """The repaired validator differs in three known programs, none ill-formed."""
    ours, theirs = disagreements(lines)
    check({k.split(":")[0]:v["codes"] for k,v in ours.items()} == LEAN_ONLY,"different programs accepted by Lean only")
    check({k.split(":")[0]:v["reason"] for k,v in theirs.items()} == RUST_ONLY,"different programs accepted by Rust only")
    check(not any(x["invalid"] for x in [*ours.values(),*theirs.values()]),"ill-formed run")
    check("internal" not in stats["answers"],"internal error of an accepted program")
    return ours, theirs


def named(keys, captures, side):
    """Functions by batch and name. Their numbers depend on the batch."""
    result = set()
    for key in keys:
        batch, fid = key.split(":")
        program = json.loads(captures[f"{batch}.{side}.json"])
        result.add(batch+":"+program["fns"][int(fid)]["name"]["name"])
    return result


def history(report, captures, before):
    """The earlier defect. `before` holds the batches that change when the
    validator compares places by their spelling."""
    stats = measure(before)
    totals = results(report["gap"],stats)
    ours, theirs = disagreements(report["gap"])
    causes = {}
    for key, x in theirs.items():
        causes.setdefault(x["reason"],set()).add(key.split(":")[0])
    wanted = {"case_"+x for x in ALIASES}
    check(not ours and set(causes) == {CHECKED,DROPPED} and causes[DROPPED] == {"case_alias_dropped"}
          and {x for x in causes[CHECKED] if x.startswith("case_")} == wanted-causes[DROPPED],"different effect of the defect")
    check(all(x["invalid"] for k,x in theirs.items() if k.split(":")[0] in wanted),"no ill-formed run")
    # The checker with the same two rules differs from the repaired validator in
    # exactly these functions, and from the unrepaired one in none.
    results(report["spelled"],measure(captures),False)
    again, rest = disagreements(report["spelled"])
    extra = {k:v for k,v in again.items() if k.split(":")[0] not in LEAN_ONLY}
    check(len(again)-len(extra) == len(LEAN_ONLY) and {k.split(":")[0] for k in rest} == set(RUST_ONLY),"another cause")
    check(named(extra,captures,"refused") == named(theirs,before,"accepted"),"another cause")
    results(report["agreed"],stats,False)
    check(disagreements(report["agreed"]) == ({},{}),"another cause")
    check([re.match(r"(\S+)\.accepted function \d+: accepted by the checker, but ",x)[1] for x in report["stopped"]]
          == sorted(wanted),"missing run of the spelling rules")
    return theirs, totals["accepted invalid"]


def older(lines, stats):
    """The programs of `data_full` have the same verdict on both sides."""
    check(lines[-1] == "Finished.","incomplete transcript")
    seen, refused, unread, runs = [], [], [], 0
    for line in lines[:-1]:
        if m := re.fullmatch(rf"(\S+) (accepted|refused) by Rust: (\d+) functions, (\d+) accepted by Lean, {COUNTS}",line):
            name, side, functions, agreed, *counts = m.groups()
            check(int(agreed) == (int(functions) if side == "accepted" else 0),"different verdict for "+name)
            if side == "accepted":
                check(counts[3] == "0","ill-formed run")
                runs += sum(map(int,counts))
            (seen if side == "accepted" else refused).append(name)
        else:
            m = re.fullmatch(r"(\S+) refused by Rust: unreadable for Lean",line)
            check(m,"unexpected line "+line)
            unread.append(m[1])
    names = sorted(n[:-5] for n in stats["files"] if n.endswith(".json"))
    check(sorted(seen+refused+unread) == names,"missing program")
    check(len(seen) == stats["programs"] and runs == stats["runs"],"different number of runs")
    check(all(name.startswith("no_") for name in refused+unread),"unexpected refusal")
    return len(seen),len(refused),len(unread),runs


def generate(work):
    tree = work/"source"
    rust.prepare(tree)
    shutil.copyfile(ROOT/rust.EXEC,tree/rust.EXEC)
    examples = tree/"crates/makoto-interp/examples"
    shutil.rmtree(examples)
    examples.mkdir()
    for name in (HARNESS,full.HARNESS):
        shutil.copyfile(HERE/name,examples/name)
    env = dict(os.environ,CARGO_TARGET_DIR=str(tree/"target"))

    def run(name, output, *more):
        output.mkdir(parents=True)
        subprocess.run(["cargo","run","-q","-j2","--locked","--offline","-p","makoto-interp",
                        "--example",name[:-3],"--",str(output),*more],cwd=tree,env=env,check=True)

    run(full.HARNESS,work/"earlier")
    run(HARNESS,work/"generated")
    target = tree/VALIDATOR
    text = target.read_text()
    for label,(old,new,cases) in RUNS.items():
        check(text.count(old) == 1,"mutation site changed: "+label)
        target.write_text(text.replace(old,new))
        everything = work/"scratch"/label
        run(HARNESS,everything,*([] if label == GAP else ["directed"]))
        target.write_text(text)
        before = {p.name for p in (work/"generated").glob("case_*.accepted.seen")}
        after = {p.name for p in everything.glob("case_*.accepted.seen")}
        check(after-before == {f"case_{x}.accepted.seen" for x in cases} and not before-after,
              f"{label} accepts {sorted(after-before)}")
        folder = work/"changed"/label
        folder.mkdir(parents=True)
        for name in sorted(p.name[:-5] for p in everything.glob("*.accepted.seen")):
            if any(not (work/"generated"/(name+ext)).exists() or
                   (work/"generated"/(name+ext)).read_bytes() != (everything/(name+ext)).read_bytes()
                   for ext in (".json",".seen")):
                for ext in (".json",".seen"):
                    shutil.copyfile(everything/(name+ext),folder/(name+ext))
        shutil.rmtree(everything)
        print("Ran changed validator",label,flush=True)
    altered(work/"generated",work/"changed")


def altered(source, folder):
    """Recorded observations with one change."""
    name = "case_join_agree.accepted"
    program, (rows,[[fid,seen]]) = (json.loads((source/(name+ext)).read_bytes()) for ext in (".json",".seen"))
    changes = {
        "Answer": (program,[["return",[1,True],seen[0][2]],*seen[1:]]),
        "Steps": (program,[[*seen[0][:2],seen[0][2]+1],*seen[1:]]),
    }
    shorter = json.loads(json.dumps(program))
    body = shorter["fns"][fid]["body"]
    check("Drop" in body[-2]["kind"],"different program")
    del body[-2]
    changes["LostDrop"] = (shorter,seen)
    for label,(core,seen) in changes.items():
        (folder/label).mkdir()
        (folder/label/(name+".json")).write_bytes(rust.canonical(core))
        (folder/label/(name+".seen")).write_text(json.dumps([rows,[[fid,seen]]],separators=(",",":")))


def exercise(tree, folder, *more):
    return machine.execute(tree,["--run",VM,*more,str(folder)])


def contrast(work, tree):
    """Changed validators and changed observations must be noticed."""
    lines = []
    for label,(_,_,cases) in RUNS.items():
        if label == GAP:
            continue
        _, theirs = disagreements(exercise(tree,work/"changed"/label))
        check(sorted(k.split(":")[0] for k in theirs) == [f"case_{x}" for x in cases]
              and all(x["invalid"] > 0 for x in theirs.values()),"unnoticed validator "+label)
        lines.extend(f"Changed validator {label} accepts {k}: {x['invalid']} ill-formed runs" for k,x in theirs.items())
    for label in ("Answer","Steps"):
        r = full.lean(tree,["--run",VM,str(work/"changed"/label)])
        found = re.search(r"case_join_agree\S* function \d+ row 0: Rust .+, Lean .+",r.stdout)
        check(r.returncode != 0 and found,"accepted changed "+label+r.stdout[-900:])
        lines.append(f"Comparison rejected {label}: {found[0]}")
    _, theirs = disagreements(exercise(tree,work/"changed"/"LostDrop"))
    check([k.split(":")[0] for k in theirs] == ["case_join_agree"] and all(x["invalid"] for x in theirs.values()),
          "unnoticed missing drop")
    lines.append("Checker refused LostDrop")
    return lines


def spelled(work, tree, new):
    """Run the checker with the spelling rules, which have no proof."""
    folder = work/"rules"
    folder.mkdir()
    text = new[CHECK]
    for old, changed in (FACTS,HOLES):
        check(text.count(old) == 1,"rule changed")
        text = text.replace(old,changed)
    (folder/(CHECK+".lean")).write_text(text)
    vm = (HERE/VM).read_text()
    check(vm.count("import "+RUN+"\n") == 1,"different import")
    (folder/VM).write_text(vm.replace("import "+RUN+"\n","import "+CHECK+"\n"))
    r = full.lean(tree,["-o",CHECK+".olean",CHECK+".lean"],[folder])
    check(r.returncode == 0,r.stdout[-1800:])

    def verdicts(source):
        r = full.lean(tree,["--run",VM,"verdicts",str(source)],[folder])
        check(r.returncode == 0,r.stdout[-1800:])
        return r.stdout.splitlines()

    small = work/"scratch"/"rules"
    stopped = []
    for case in ALIASES:
        shutil.rmtree(small,ignore_errors=True)
        small.mkdir(parents=True)
        for ext in (".json",".seen"):
            shutil.copyfile(work/"changed"/GAP/f"case_{case}.accepted{ext}",small/f"case_{case}.accepted{ext}")
        r = full.lean(tree,["--run",VM,str(small)],[folder])
        found = re.search(r"case_\S+ function \d+: accepted by the checker, but .+",r.stdout)
        check(r.returncode != 0 and found,"no ill-formed run of "+case)
        stopped.append(found[0])
    return dict(spelled=verdicts(work/"generated"),agreed=verdicts(work/"changed"/GAP),stopped=stopped)


def statement(text, theorem):
    """First and last line of one declaration, and the text up to its end."""
    begin = re.search(rf"^theorem {re.escape(theorem)}(?=\s)",text,re.M).start()
    end = text.find("\n\n",begin)
    check(end > begin,"unterminated theorem")
    return text[:begin].count("\n")+1, text[:end].count("\n")+1, text[:end+1]


def reject(work, tree, new, label):
    first, old, changed, last, theorem = PROOFS[label]
    check(new[first].count(old) == 1,"mutation site changed: "+label)
    folder = work/"proofs"/label
    folder.mkdir(parents=True)
    altered = new | {first:new[first].replace(old,changed)}
    for name in MODULES[MODULES.index(first):MODULES.index(last)]:
        (folder/(name+".lean")).write_text(altered[name])
        r = full.lean(tree,["-o",name+".olean",name+".lean"],[folder])
        check(r.returncode == 0,f"{label} failed early in {name}\n{r.stdout[-1800:]}")
    begin, end, text = statement(altered[last],theorem)
    space = SPACE+("Example" if last == INSTANCE else "")
    (folder/(last+".lean")).write_text(text+"end "+space.rstrip(".")+"\n")
    r = full.lean(tree,[last+".lean"],[folder])
    errors = [int(x) for x in re.findall(re.escape(last)+r"\.lean:(\d+):\d+: error",r.stdout)]
    check(r.returncode != 0 and errors and all(begin <= x <= end for x in errors),
          f"{label} did not stop at {theorem}\n{r.stdout[-1800:]}")
    line = f"{theorem} rejected {label}"
    print(line,flush=True)
    return line


def validate(report, info, captures, previous, changed):
    stats = measure(captures)
    check(report["inputs"] == info,"different sources")
    check(report["coverage"] == stats and report["earlier"] == previous,"different observations")
    check(report["changed"] == {k:digest(v) for k,v in changed.items()},"different changed observations")
    check(set(report["proof"]) == set(info["lean"]) | set(info["parents"]),"missing module replay")
    check(all("sorryAx" not in x and "error:" not in x for xs in report["proof"].values() for x in xs),
          "invalid checker output")
    check(re.fullmatch(r"Audited \d+ theorem declarations\.",report["audit"]),"assumption audit")
    seen, refused, unread, runs = older(report["old"],previous)
    totals = results(report["results"],stats)
    ours, theirs = expected(report["results"],stats)
    gap, broken = history(report,captures,{k.split("/")[1]:v for k,v in changed.items() if k.startswith(GAP+"/")})
    check(report["rejected"] == [f"{PROOFS[k][4]} rejected {k}" for k in PROOFS],"missing proof control")
    cases = [f"case_{x}" for label,(_,_,xs) in RUNS.items() if label != GAP for x in xs]
    check([m[1] for x in report["compared"] if (m := re.match(r"Changed validator \S+ accepts (\S+):\d+: ",x))] == cases
          and [m[1] for x in report["compared"] if (m := re.match(r"Comparison rejected (\S+):",x))] == ["Answer","Steps"]
          and report["compared"][-1] == "Checker refused LostDrop","missing comparison control")
    accepted, declined = stats["functions"]["accepted"], stats["functions"]["refused"]
    print(report["audit"])
    print(f"Earlier programs: {seen} accepted by both, {refused+unread} refused by both"
          f" ({unread} of them unreadable for Lean), {runs} matching runs.")
    print(f"Generated functions: Rust accepts {accepted} and refuses {declined}."
          f" All {totals['accepted runs']} runs of accepted functions match.")
    print(f"Rust alone accepts {len(theirs)}, Lean alone accepts {len(ours)}. None of them has an ill-formed run.")
    print(f"With the spelling rules Rust accepts {accepted+len(gap)} and refuses {declined-len(gap)}. Then it alone accepts"
          f" {len(gap)+len(theirs)}, {sum(x['invalid'] > 0 for x in gap.values())} of them with {broken} ill-formed runs.")
    print(f"{len(PROOFS)} changed definitions, {len(RUNS)} changed validators"
          " and 3 changed observations rejected.")


def tampered(folder):
    return {p.parent.name+"/"+p.name:p.read_bytes() for p in sorted((folder/"changed").glob("*/*"))}


def rerun(work, jobs, new, old, info):
    work.mkdir()
    generate(work)
    captures, previous = full.files(work/"generated"), full.measure(full.files(work/"earlier"))
    stats = measure(captures)
    tree = work/"lean"
    tree.mkdir()
    proof = {**machine.replay(tree,old,jobs),**machine.replay(tree,new,jobs)}
    audited = machine.execute(tree,["--stdin"],audit(new))
    check(len(audited) == 1,"unexpected audit output")
    print(*audited,flush=True)
    (tree/VM).write_bytes((HERE/VM).read_bytes())
    before = exercise(tree,work/"earlier")
    lines = exercise(tree,work/"generated")
    print(*(x for x in lines if " only" in x),sep="\n",flush=True)
    gap = exercise(tree,work/"changed"/GAP)
    rules = spelled(work,tree,new)
    print(*rules["stopped"],sep="\n",flush=True)
    compared = contrast(work,tree)
    print(*compared,sep="\n",flush=True)
    rejected = [reject(work,tree,new,label) for label in PROOFS]
    report = dict(inputs=info,proof=proof,audit=audited[0],coverage=stats,earlier=previous,old=before,results=lines,
                  gap=gap,**rules,changed={k:digest(v) for k,v in tampered(work).items()},
                  compared=compared,rejected=rejected)
    raw = machine.scalar.canonical(report)
    (work/"report.json").write_bytes(raw)
    validate(report,info,captures,previous,tampered(work))
    check(inputs(sources(),parents()) == info,"inputs changed during replay")
    print(digest(raw),flush=True)
    check(digest(raw) == PIN,"different report")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--work",type=Path,help="new folder for a complete run")
    mode.add_argument("--archive",type=Path,help="folder of an earlier complete run")
    parser.add_argument("--jobs",type=int,default=2,choices=(1,2))
    args = parser.parse_args()
    new, old = sources(), parents()
    info = inputs(new,old)
    if args.archive:
        folder = args.archive.resolve()
        raw = (folder/"report.json").read_bytes()
        check(digest(raw) == PIN,"wrong report digest")
        validate(json.loads(raw),info,full.files(folder/"generated"),
                 full.measure(full.files(folder/"earlier")),tampered(folder))
        print("No Rust or Lean execution.")
        return
    rerun(args.work.resolve(),args.jobs,new,old,info)


if __name__ == "__main__":
    main()
