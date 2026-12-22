"""Bind the counter recognizer to ordered canonical release identities."""
from argparse import ArgumentParser
from hashlib import sha256
import gzip
import json
from pathlib import Path
import subprocess

import loan_counter_rebase as rebase
import loan_recognize as recognize

machine, check, obs = rebase.machine, rebase.check, rebase.obs
NS = recognize.NS + "Issuance"
THIRD = rebase.NS + ".Third"
PREFIX = "LoanRecognizeRelease"

# Untrusted SHA-256 block boundaries for reduced proof terms. Each cut
# equality, domain, length and the outgoing digest are proved in Lean.
CORE3 = (450004735,658275300,3122258442,3335062755,2607583100,3650320325,2111898187,1373969191)
CORE4 = (492431968,4093118730,2127273859,2637385530,3418947033,2072328689,2395727422,2374231576)
OFUDA = (693781460,1852312100,3752878963,4148173714,4287929808,862345821,4142489516,2661835645)
CUTS = {
    18:(81,(3851624683,2670354507,2162382413,3423340665,75179036,313713262,1647248272,669212781)),
    22:(56,(2164247868,1735686157,3443392003,2896823965,1129638074,238995485,2436433660,654801745)),
    23:(66,(4122296462,3146031618,1918477525,4207775835,72970433,4276492705,780519008,3615935337)),
    27:(42,(1002172285,2938362303,1501509654,1364445304,1718542634,1081212174,2197364403,2077708756))}
CUTS.update({19:CUTS[18],24:CUTS[23],25:CUTS[22],26:CUTS[22]})
SHARED = {17:17,20:20,21:21,28:26,29:27}


def issued(code):
    return (code.replace(rebase.NS,THIRD).replace("import LoanRebase", "import "+PREFIX)
            .replace("import "+PREFIX+"Chain", "import LoanRebaseChain")
            .replace("import "+PREFIX+"\n", "import LoanRebase\n"))


def reductions(folder):
    doc = obs.read(folder/"arith.ofuda")
    goals = obs.read(folder/"inventory.json")["goals"]
    check(len(doc["obligations"])==len(goals)==29,"unexpected number of obligations")
    raw = rebase.hashes(folder,ofuda_mid=OFUDA,core_mids=[*rebase.CORE_MIDS[:2],CORE3])
    raw["LoanRebaseOfuda"] = raw["LoanRebaseOfuda"].replace("64*78","64*90").replace("n := 78","n := 90")
    code = raw["LoanRebaseCore"]
    fourth = rebase.link.state(CORE4)
    code = code.replace("def word4 : State :=",f"""def from4 := from3.drop (64*68)
def word4 : State := {fourth}
def word5 : State :=""")
    code = code.replace("chain word3 from3 = word4", """chain word3 (from3.take (64*68)) = word4 := by decide +kernel
theorem cut5 : chain word4 from4 = word5""")
    code = code.replace("(pad msgCore) = word4", "(pad msgCore) = word5")
    raw["LoanRebaseCore"] = code.replace("cut3 cut4))",
        "cut3 (through (xs := from3) (n := 68) (by decide +kernel) cut4 cut5)))")
    goal_proofs,_ = rebase.tail_goals(doc,goals)
    for i,(n,mid) in CUTS.items():
        name = f"Goal{i}"
        source = goal_proofs["LoanRebase"+name]
        split = rebase.link.split(name,"goal",goals[i-1]["digest"],n,halfway=mid)
        raw["LoanRebase"+name] = source[:source.index("theorem hash"+name)] + split + source[
            source.index("theorem checked"+name):]
    return {k.replace("LoanRebase",PREFIX):issued(v) for k,v in raw.items()}


OBSERVED = "30ea7350b31b7bff959adfe90da09fa149c0400fa703ed37be860549cbf617fb"
ACTIVE = "Makoto.S1.Bridge.LoanGoals.LoanWeights.Released"
SUFFIX = range(17,30)
PIN = "45dece36152da2aa74c7894a8bc8fda91c9417e62104d096a7ade263c29983cf"


def capture(path, archive, harness):
    import loan_weights
    rows = rebase.observe(path,harness)+loan_weights.observe(path,harness)
    archive.mkdir()
    with (archive/"observed.json.gz").open("xb") as out:
        out.write(gzip.compress(obs.canonical(rows),mtime=0))


def scalar(i, folder, doc, goal, t):
    """Render the signed rows and exact host dispatches observed in production."""
    import loan_weights
    row = doc["obligations"][i-1]
    name = obs.identity.file_key(row["evidence"])
    raw = (folder/"arith.evidence"/name).read_bytes()
    origin = dict(id=goal["id"],base=doc["base"],goal=goal["digest"])
    check(t["expected"]==dict(origin,profile="makoto-linear/3") and
          obs.canonical(dict(origin,weights=t["weights"],translation="direct",
                             profile=obs.identity.PROFILE_4))==raw,"wrong scalar evidence")
    check(t["id"]==row["id"]==goal["id"] and t["digest"]==row["goal"]==goal["digest"] and
          t["selector"]=="direct" and t["statement"]==goal["statement"] and
          t["definitions"]==(folder/"definitions.txt").read_text(),"wrong scalar goal")
    dag, = t["dags"]
    actual = t["goal"]
    slots = [[n,c if type(c) is str else "List MakotoPkg.m_main.T_Pair"]
             for n,c in zip(goal["binders"],goal["carriers"],strict=True)]
    omitted = {43,44,45} if i in (18,19) else set()
    check(actual["binders"]==slots and actual["statement"]==t["statement"] and
          t["statement"].endswith(actual["claim"]) and len(actual["hyps"])==len(goal["hyps"]) and
          all(h in t["statement"] for h in actual["hyps"]) and
          dag["goal"]==actual and dag["branches"]==t["branches"] and
          dag["included"]==["∀" not in h and j not in omitted for j,h in enumerate(actual["hyps"],1)]
          and dag["columns"]==list(range(len(slots))), "wrong direct observation")
    signed = []
    for matrix,ws,call in zip(t["branches"],t["weights"],t["calls"],strict=True):
        rows = [[obs.mixed.dag.integer(x) for x in r] for r in matrix]
        check(len(rows)==len(ws) and all(len(r)==len(slots)+1 for r in rows) and
              all(type(w) is int and 0<=w<2**63 for w in ws) and
              obs.mixed.core.matrix(rows,ws)[0]==call,"wrong host matrix invocation")
        signed.append(rows)
    header = loan_weights.header("LoanWeightsSound",PREFIX+"Suffix").replace(
        "namespace "+loan_weights.NS,"namespace "+ACTIVE).replace("open "+rebase.NS,
        "open "+THIRD).replace(" Makoto.S1.CoreVC.Native.Example","")
    host = ", ".join(f".invoke {c['cells']} {c['weights']} {c['columns']}" for c in t["calls"])
    code = header+f"""
def observed{i} : Signed := {signed}
def sent{i} : Prepared := some ({len(slots)}, Prefix.concrete observed{i})
theorem host{i} : issued sent{i} scalar{i}.weights = some [{host}] := by decide +kernel
theorem run{i} : ShortWire.verify 8192 sent{i} scalar{i}.weights = some () := by decide +kernel
end {ACTIVE}
"""
    return code,dict(id=t["id"],columns=len(slots),rows=list(map(len,signed)))


def justify(i,t):
    """Reuse the checked-premise templates at each matching semantic role."""
    import loan_nested_sparse as sparse
    import re
    role = {23:23,24:23,25:22,26:24,27:25,28:26,29:27}.get(i,i)
    text = sparse.proof(role,t)
    text = text.replace("import LoanNestedClaims","import LoanCanonicalRelease\nimport "+PREFIX+f"Run{i}")
    text = text.replace("namespace "+sparse.NS,"namespace "+ACTIVE+"\nopen "+sparse.NS)
    text = text.replace("end "+sparse.NS,"end "+ACTIVE)
    text = text.replace(sparse.claims.NS,THIRD).replace(sparse.claims.MATH,recognize.family.NS+".Release")
    text = re.sub(r"\b(support|active|sent_again|sent|scalar|host|run|excludes|justifies|goal|valid)"
                  +str(role)+r"(?=_|\b)",lambda m:m[1]+str(i),text)
    text = text.replace(f"goal{i}",f"claim{i}")
    if i in (18,23,24):
        check(text.count("exact h29")==1,"missing direct proof")
        text = text.replace("exact h29","exact h34 h32" if i==18 else
                            "exact (unreachable_arm h31 h32 h37 h38).elim")
    return text


def evidence(bundle, root, archive):
    import loan_canonical
    path = root/"canonical/release"
    traces = json.loads(gzip.decompress((archive/"observed.json.gz").read_bytes()))
    check(sha256(obs.canonical(traces)).hexdigest()==OBSERVED and len(traces)==29,
          "wrong native trace inventory")
    check(all(t["kernel"]==traces[0]["kernel"] for t in traces),"mixed kernels")
    rows,doc,info = rebase.compare(path,bundle/"ownership",traces[:16],validator=loan_canonical.validate)
    goals = obs.read(path/"inventory.json")["goals"]
    old = obs.read(root/"nested/inventory.json")["goals"]
    files,_ = rebase.file_proofs(rows,doc)
    third = {"LoanRebaseFiles":files,
             "LoanRebaseSuffix":rebase.suffix_files(path,doc,goals,total=29),
             "LoanRebaseInputs":rebase.input_proofs(path,goals),**rebase.tags(doc)}
    ledger = ("import "+PREFIX+"Index\n"+rebase.ledger(doc)).replace(
        "receive tree","__READER__ tree").replace("receive manifest","__READER__ manifest")
    # Isolate the encoding witnesses from the ordered base reduction.
    # Each of the two modules must fit the same kernel memory limit.
    first, second = ledger.split("def dataBase :",1)
    third["LoanRebaseManifest"] = first + rebase.END
    second = second.replace("dataBase := by decide +kernel",
                            "dataBase := by\n  rw [orderedBytes]\n  decide +kernel")
    third["LoanRebaseLedger"] = (rebase.header("LoanRebaseManifest","LoanRebasePayload") +
                                 "def dataBase :" + second)
    new = {k.replace("LoanRebase",PREFIX):issued(v).replace("__READER__",NS+".ledger")
           for k,v in third.items()}
    for i,j in SHARED.items():
        check(goals[i-1]["statement"]==old[j-1]["statement"] and goals[i-1]["digest"]==old[j-1]["digest"],
              "different shared goal")
        q = rebase.link.quote
        new[PREFIX+f"Goal{i}"] = issued(rebase.header(f"LoanNestedGoal{j}") + f"""
def textGoal{i} : String := Second.textGoal{j}
theorem originalGoal{i} : textGoal{i} = {q(goals[i-1]['statement'])} := Second.originalGoal{j}
theorem checkedGoal{i} :
    Identity.hash "goal" (Identity.goal goalFields textGoal{i}) = some {q(goals[i-1]['digest'])} :=
  Second.checkedGoal{j}
""" + rebase.END)
    extra = []
    for i in SUFFIX:
        code,detail = scalar(i,path,doc,goals[i-1],traces[i-1])
        extra.append(detail)
        new[PREFIX+f"Run{i}"] = code
        new[PREFIX+f"Proof{i}"] = justify(i,traces[i-1])
    info.update(scalar=extra,all_traces=OBSERVED)
    return new,info


HAND = ("Index","Rows","","Earlier","Latest","Controls","Payload")
ROOT = PREFIX+"Controls"
VM = PREFIX+"VM.lean"
GENERAL = """authenticate_iff inspect_iff read_iff samePack readList lengths position ids distinct
             anchored issued sound realized execution unique aligned wrongLabel repeated changed
             header earlierMatch earlierInspection earlierIssued earlierComplete labelMismatch
             latestMatch latestInspection latestIssued latestComplete bases arithmetic statements reachable viaReplay accepted both
             separate shuffle reorder disjoint cross negative""".split()
EXPECTED = [
    "27 positions, 10843 Ofuda bytes, 19581 Core bytes, 13 syntax fuel, 2 temporaries.",
    "Rejected 16 input changes, 7 rehashed headers, 4 rehashed receipt substitutions.",
    "29 positions, 11462 Ofuda bytes, 20200 Core bytes, 16 syntax fuel, 3 temporaries.",
    "Rejected 16 input changes, 7 rehashed headers, 4 rehashed receipt substitutions."]


def targets():
    names = [NS+"."+s for s in GENERAL]
    for n in ("recomputed","named","claimed","ordered","hashCore","hashOfuda","hashBase",
              "readManifest","ofudaBytes","packed","issued","original","decoded","encoded","align","rebased",
              "orderedBytes","orderedBase","rowsBytes","rowBytes"):
        names.append(THIRD+"."+n)
    names.extend(THIRD+".tag"+str(i) for i in range(1,30))
    names.extend(THIRD+".checkedGoal"+str(i) for i in SUFFIX)
    names.extend(ACTIVE+"."+s+str(i) for i in SUFFIX for s in ("host","run","sent_again","excludes","valid"))
    return names


def walk():
    """Check execution independence and the source of all certificate conclusions."""
    template = recognize.walk()
    def array(names):
        return "#[" + ",".join(chr(96)+n for n in names) + "]"
    rec = recognize.NS
    ns = NS+"."
    third = THIRD+"."
    first = rec+"older"
    later = rec+"newer"
    general = [ns+n for n in ("sound","issued","anchored","position","inspect","authenticate",
                "ledger","read","realized")]+[rec+"checked",rec+"sound","Makoto.S1.CoreVC.Native.Verify.parse"]
    positive = [ns+"latestIssued",ns+"latestComplete",ns+"statements",later,third+"recomputed",
                third+"hashOfuda",third+"hashCore",third+"hashBase",third+"issued",third+"decoded",
                third+"align",third+"rebased"]
    positive.extend(ACTIVE+".run"+str(i) for i in SUFFIX)
    positive.extend(ACTIVE+".valid"+str(i) for i in SUFFIX)
    proofs = [ACTIVE+".valid"+str(i) for i in SUFFIX]+[third+"original"]
    proofs.extend(ACTIVE+".excludes"+str(i) for i in (17,19,21,22,25,26,27,28))
    prior_proofs = [recognize.family.NS+".Release.proof"+str(i) for i in SUFFIX]
    active = [ACTIVE+".valid"+str(i) for i in SUFFIX if i not in (23,24)]
    inactive = [ACTIVE+".valid"+str(i) for i in (23,24)]
    positive.extend([ns+"viaReplay",ns+"reachable",recognize.family.NS+".Release.returns_value"])
    groups = [(ns+"execution",general,[first,later,ns+"earlierIssued",ns+"latestIssued",third+"hashCore"]),
              (ns+"statements",proofs,prior_proofs),
              (ns+"reachable",active,prior_proofs+inactive),
              (ns+"accepted",positive,[first,ns+"earlierComplete"]+prior_proofs)]
    rows = ",\n    ".join(f"({chr(96)}{name}, {array(need)}, {array(exclude)})"
                         for name,need,exclude in groups)
    prefix, suffix = template.split("  for (root,need,excluded) in #[",1)
    _, tail = suffix.split("] do\n",1)
    return prefix.replace("import LoanRecognizeRefuse","import "+ROOT)+(
        "  for (root,need,excluded) in #["+rows+"] do\n"+tail)


def projection(bundle,root,archive):
    parents,previous,audit,scan,vm = recognize.projection(bundle,root)
    raw = (root/"recognize/report.json").read_bytes()
    core = {f:recognize.digest((root/f).read_bytes()) for f in recognize.FILES}
    expected = dict(rules=recognize.rules.PIN,imports=machine.digests(parents),proof=machine.digests(previous),
        scripts=machine.digests(dict(audit=audit,walk=scan,vm=vm)),core=core)
    check(recognize.digest(raw)==recognize.PIN and json.loads(raw)["inputs"]==expected,
          "changed recognizer release or proof sources")
    prior = parents|previous
    generated,production = evidence(bundle,root,archive)
    new = {PREFIX+s:(machine.HERE/(PREFIX+s+".lean")).read_text() for s in HAND}
    for group in (reductions(root/"canonical/release"),generated):
        check(not new.keys()&group.keys(),"generated module conflict")
        new.update(group)
    check(not prior.keys()&new.keys() and
          machine.closure(prior|new,[ROOT])==prior|new,"detached or shadowed module")
    modules = sorted(new)
    audit = machine.scalar.verified.theorem_audit(modules,targets(),[ROOT])
    scan = walk()
    vm = (machine.HERE/VM).read_text()
    labels = [obs.tagged("ofuda",(root/fragment/"arith.ofuda").read_bytes())
              for fragment in ("nested","canonical/release")]
    scripts = machine.digests(dict(audit=audit,walk=scan,vm=vm))
    inputs = dict(parent=recognize.PIN,imports=machine.digests(prior),proof=machine.digests(new),
                  scripts=scripts,production=production,core=core,labels=labels,
                  prelude=obs.sha(obs.identity.PRELUDE))
    return prior,new,audit,scan,vm,inputs


def finish(tree,root,vm,inputs):
    (tree/VM).write_text(vm)
    files = [str(obs.identity.PRELUDE),str(root/"nested"),str(root/"canonical/release")]
    return machine.execute(tree,["--run",VM,*files,*inputs["labels"]])


def summarize(inputs,reports,assumptions,dependencies,vm):
    check(set(reports)==set(inputs["proof"]),"incomplete proof replay")
    check(len(assumptions)==1 and assumptions[0].startswith("Audited "),"incomplete theorem audit")
    check(len(dependencies)==4 and all(row.startswith("Verified ") for row in dependencies),
          "incomplete semantic dependency audit")
    check(vm==EXPECTED,"wrong release results or control failures")
    return recognize.flow.canonical(dict(inputs=inputs,reports=reports,assumptions=assumptions,
                                         dependencies=dependencies,vm=vm))


def main():
    import shutil
    from tempfile import TemporaryDirectory
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--bundle",required=True,type=Path)
    parser.add_argument("--dispatch",required=True,type=Path)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--archive",type=Path)
    mode.add_argument("--work",type=Path)
    traces = parser.add_mutually_exclusive_group()
    traces.add_argument("--harness",type=Path)
    traces.add_argument("--observed",type=Path)
    parser.add_argument("--checked",action="append",type=Path,default=[],
                        help="trust previously checked parent objects after matching every source")
    parser.add_argument("--jobs",type=int,choices=(1,2),default=1)
    parser.add_argument("--emit",type=Path,help="optional fresh directory for reconstructed proof sources")
    args = parser.parse_args()
    if args.archive and (args.checked or args.harness or args.observed):
        parser.error("offline comparison does not take tools, objects or alternative traces")
    if args.work and not (args.harness or args.observed):
        parser.error("use --harness or --observed with --work")
    root = args.dispatch.resolve()
    packet = (args.work or args.archive).resolve()
    if args.work:
        check(not packet.exists(),"choose a new packet directory")
        if args.harness:
            capture(root/"canonical/release",packet,args.harness.resolve())
        else:
            packet.mkdir()
            shutil.copyfile(args.observed,packet/"observed.json.gz")
    prior,new,audit,sweep,vm,inputs = projection(args.bundle.resolve(),root,packet)
    print(f"Matched {len(prior)} prior and {len(new)} new modules, 56 ordered receipts.",flush=True)
    if args.emit:
        args.emit.mkdir()
        for name,code in (prior|new).items():
            dest = args.emit/machine.loans.proof.file(name)
            dest.parent.mkdir(exist_ok=True,parents=True)
            dest.write_text(code)
        (args.emit/(PREFIX+"Audit.lean")).write_text(audit)
        (args.emit/(PREFIX+"Walk.lean")).write_text(sweep)
        (args.emit/VM).write_text(vm)
    if args.archive:
        raw = (packet/"report.json").read_bytes()
        check(recognize.digest(raw)==PIN,"changed release report")
        result = json.loads(raw)
        check(summarize(inputs,result["reports"],result["assumptions"],result["dependencies"],
                        result["vm"])==raw,"different source, observation or replay")
        print("Matched both releases, production traces and sealed checks without Lean.")
        return
    version = subprocess.check_output(["lean","--version"],text=True)
    check(version.startswith("Lean (version 4.30.0,"),"requires Lean 4.30.0")
    with TemporaryDirectory(prefix="counter-release-") as tmp:
        tree = Path(tmp).resolve()
        if args.checked:
            machine.load_dependencies(tree,[d.resolve() for d in args.checked],prior)
            print("Trusting earlier objects after matching their sources.",flush=True)
        else:
            machine.replay(tree,prior,args.jobs)
        reports = machine.replay(tree,new,args.jobs)
        assumptions = machine.execute(tree,["--stdin"],audit)
        dependencies = machine.execute(tree,["--stdin"],sweep)
        outputs = finish(tree,root,vm,inputs)
    raw = summarize(inputs,reports,assumptions,dependencies,outputs)
    (packet/"report.json").write_bytes(raw)
    print(*assumptions,*dependencies,*outputs,recognize.digest(raw),sep="\n")


if __name__=="__main__":
    main()
