"""Check ordered byte effects for ranked mutable-reference calls."""
from argparse import ArgumentParser
from hashlib import sha256
import gzip
import json
import os
from pathlib import Path
import subprocess
import tempfile

import loan_summaries as summaries

lengths, machine, check, obs = summaries.lengths, summaries.machine, summaries.check, summaries.obs
NS = summaries.BASE + ".Forward"
EX = lengths.NS + ".ForwardExample"


def instance(path):
    parts = [lengths.common("ForwardExample","BorrowCertSigned","LoanForwardProgram",
                            defs=(path/"definitions.txt").read_text()), lengths.core(path)]
    for i,row in enumerate(lengths.details(path),1):
        source = lengths.evidence(i,row)
        if i == 3:
            check(row[1]["translation"] == "congruence","changed return selector")
            source = (source.replace("witness4","witness12").replace("ran4","ran12")
                      .replace("firstUpper","(finalWrite 1)")
                      .replace("collapsed .bounds","collapsed .congruence"))
        parts.append(source)
    parts.append("end "+EX+"\n")
    return "".join(parts)


MUTATIONS = [(b"d.left.data[10]", b"d.left.data[11]", "main::left#s0.bounds.1"),
             (b"d.left.data[2]", b"d.left.data[11]", "main::swap#s1.bounds.1")]


def capture(root, compiler, observer, harness):
    root.mkdir()
    path = root/"Forward"
    with tempfile.TemporaryDirectory(prefix="loan-forward-") as tmp:
        rejected = lengths.loan_counter.produce(Path(tmp).resolve(),path,compiler,observer,
                                                 fixture="LoanForward.mkt",mutations=MUTATIONS)
    (root/"controls.json").write_bytes(obs.canonical(rejected))
    traces = lengths.rebase.observe(path,harness)
    (root/"observed.json.gz").write_bytes(gzip.compress(obs.canonical(traces),mtime=0))
    with tempfile.TemporaryDirectory(prefix="forward-interpreter-") as tmp:
        work = Path(tmp).resolve()
        exe = work/"observe"
        subprocess.run(["sh",DRIVER,work,RUST,exe],check=True,
                       env=dict(os.environ,CARGO_BUILD_JOBS="1"))
        raw = subprocess.check_output([exe,path/"core.json"])
        (root/"interpreter.json.gz").write_bytes(gzip.compress(raw,mtime=0))


ARCHIVE = "89514698fa37bc44ddd500ed92806406441d5e0579b3fa07627e446d8c8c9457"
OBSERVED = "28aa743648b9c81a23b988750cac0de078d88a31e0548704e24fd7de3ee6bf15"
PIN = "c132e7e505cc63525d321bd597fac8557962e3ab53e00a1eeab046bc6824dfd9"
HAND = "Effect Segment Call Program Origins Trace Sample Batch Controls Evaluate".split()
ROOT = "LoanForwardEvaluate"
CONTROLS = "dropped reversed flatRank missing previous wrongName projectedArgument".split()


DRIVER = machine.HERE.parent/"NativeProof/interpreter_driver.sh"
RUST = machine.HERE/"loan_forward.rs"
# The sealed packet predates the Makoto probe. Its driver identity is
# historical metadata. Fresh captures bind the full build and link driver.
ARCHIVED_DRIVER = "e8521bfa445a9b48fc152001f4e85c8002ed5bf3285dcbc5111ae5d94adc6bec"
# The two launcher versions linked byte-identical loan_forward and
# loan_counter observers with the same Cargo artifacts and output paths.
# Requalify the adapter before using a changed driver with the old report.
REPLAY_DRIVER = "092c54b4a15ea0443a6f59f8f1fbe6c3cad1bf8af4b9220b9fc9b44c05a772af"
RUNS = "875e43b72346dbc4aedefc83a74f19fec744db1cb6db6cba5a8e7ab1f5cabe90"
EVAL = """import Lean
import LoanForwardEvaluate
open Lean Makoto.S1.Loans.Nested.Borrow.Lengths.ForwardExample
#eval IO.println (toJson examples).compress
"""


def observed_rows(root):
    raw = gzip.decompress((root/"interpreter.json.gz").read_bytes())
    check(sha256(raw).hexdigest()==RUNS,"different interpreter results")
    rows = json.loads(raw)
    expected = []
    for i,n in enumerate([3,3,11,17,35],5):
        for x in range(256):
            before = [(x+89*j)%256 for j in range(22)]
            after = before.copy()
            if i != 6:
                after[10] = 101
            if i != 5:
                after[15] = 197
            if i >= 7:
                after[2] = 79
            expected.append([i,n,0,before,after])
    check(rows==expected,"wrong run order, cost or byte effect")
    return [[i,*before,*after] for i,_,_,before,after in rows]


def driver_digest():
    probes = DRIVER.parent / "probes"
    files = [DRIVER, DRIVER.parent / "probe.sh", probes / "Kamotsu.toml",
             *sorted((probes / "src").rglob("*.mkt"))]
    return sha256(obs.canonical({str(p.relative_to(DRIVER.parent)): obs.sha(p) for p in files})).hexdigest()


def sealed_driver():
    check(driver_digest() == REPLAY_DRIVER, "changed forwarding probe or link command")
    return ARCHIVED_DRIVER


def validate(root, kernel, driver=None):
    path = root/"Forward"
    release = lengths.loan_counter.validate(path,archive=ARCHIVE,fixture="LoanForward.mkt",total=3)
    traces = json.loads(gzip.decompress((root/"observed.json.gz").read_bytes()))
    check(sha256(obs.canonical(traces)).hexdigest()==OBSERVED,"wrong native observations")
    rejected = obs.read(root/"controls.json")
    check(rejected==[name for _,_,name in MUTATIONS]+["O0804"],"wrong release controls")
    doc = obs.read(path/"arith.ofuda")
    definitions = (path/"definitions.txt").read_text()
    selectors = []
    for (goal,cert,data),tr,pos in zip(lengths.details(path),traces,[4,4,12],strict=True):
        check(tr["kernel"]==kernel,"changed embedded checker")
        audited = obs.row(pos,goal,tr,doc,data,definitions)
        check(audited["matrices"]==[[[-1]]] and cert["weights"]==[[1]],"changed signed claim")
        selectors.append([goal["id"],cert["translation"]])
    observations = observed_rows(root)
    runs = dict(trace=RUNS,source=obs.sha(RUST),driver=driver or sealed_driver(),count=len(observations),
                evaluation=sha256(EVAL.encode()).hexdigest(),
                rows=sha256(obs.canonical(observations)).hexdigest())
    return dict(release=release,traces=OBSERVED,selectors=selectors,controls=rejected,interpreter=runs,
                compiler=lengths.loan_counter.COMPILER,observer=lengths.loan_counter.OBSERVER,
                harness=obs.HARNESS)


def targets():
    general = """descended assigned next regionRun segment passed resume discharged origin closed sound
                 release authorized supported localized Trace.steps account checkedGraph coverage""".split()
    specific = """encoded projected received grant1 grant2 grant3 original1 original2 original3
                  left right swap accepted receivedGuarantee admitted writes batch origins checked executed called entered observation""".split()
    return ([NS+"."+n for n in general]+[EX+"."+n for n in specific]+
            [EX+".Controls."+n for n in CONTROLS])


def dependency_audit(modules):
    """Inspect all new terms and use a known dependency as a sensitivity check."""
    template = summaries.dependency_audit(modules)
    mappings = [("import LoanSummaryControls\nimport LoanSummaryFamily", "import "+ROOT),
                (summaries.names(summaries.assertions()),summaries.names(targets())),
                (summaries.BASE+".Lengths.Merged.total",summaries.BASE+".Lengths.Calls.residual")]
    for old,new in mappings:
        check(template.count(old)==1,"changed semantic auditor")
        template = template.replace(old,new)
    return template


def projection(owner, artifacts, packet, *, driver=None):
    prior, extra, _, _, old = summaries.projection(owner,artifacts)
    raw = (artifacts/"summaries/report.json").read_bytes()
    check(sha256(raw).hexdigest()==summaries.PIN,"changed parent report")
    parent = json.loads(raw)
    check(summaries.summary(old,parent["replay"],parent["assumptions"],parent["dependencies"])==raw,
          "source or earlier release changed")
    prior.update(extra)
    observed = json.loads(gzip.decompress((artifacts/"rebase/observed.json.gz").read_bytes()))
    production = validate(packet,observed[3]["kernel"],driver)
    new = {"LoanForward"+n:(machine.HERE/f"LoanForward{n}.lean").read_text() for n in HAND}
    new["LoanForwardEvidence"] = instance(packet/"Forward")
    check(not new.keys() & prior.keys(),"module name collision")
    needed = machine.closure({**prior,**new},[ROOT])
    check(new.keys()<=needed.keys(),"detached module")
    dependencies = {k:v for k,v in prior.items() if k in needed}
    audit = lengths.rebase.scalar.verified.theorem_audit(sorted(new),targets(),[ROOT])
    sweep = dependency_audit(new.keys())
    inputs = dict(parent=summaries.PIN,prior=machine.digests(dependencies),extension=machine.digests(new),
                  production=production,exclusions=summaries.BLOCKED,controls=CONTROLS,
                  audit=sha256(audit.encode()).hexdigest(),sweep=sha256(sweep.encode()).hexdigest())
    return dependencies,new,audit,sweep,inputs


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--bundle",required=True,type=Path,help="ownership packet or enclosing bundle")
    parser.add_argument("--artifacts",required=True,type=Path,help="root with the parent packets")
    parser.add_argument("--packet",type=Path,help="alternate packet directory, new with --compiler")
    parser.add_argument("--compiler",type=Path)
    parser.add_argument("--observer",type=Path)
    parser.add_argument("--harness",type=Path)
    parser.add_argument("--checked-dependencies",action="append",type=Path)
    parser.add_argument("--emit",type=Path)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--report",type=Path)
    mode.add_argument("--check-report",type=Path)
    args = parser.parse_args()
    owner = args.bundle.resolve()
    if (owner/"ownership").is_dir():
        owner /= "ownership"
    check(not args.report or not args.report.exists(),"choose a new report")
    artifacts = args.artifacts.resolve()
    packet = args.packet.resolve() if args.packet else artifacts/"forward"
    tools = [args.compiler,args.observer,args.harness]
    check(not (args.check_report and (args.checked_dependencies or any(tools))),"offline mode")
    if any(tools):
        check(all(tools) and args.packet,"supply all tools and a new --packet path together")
        driver = driver_digest()
        capture(packet, *(tool.resolve() for tool in tools))
        check(driver == driver_digest(), "changed interpreter driver during capture")
    else:
        driver = None
    prior,new,audit,sweep,inputs = projection(owner,artifacts,packet,driver=driver)
    print(f"Matched {len(prior)} parent modules and {len(new)} new modules. "
          "Three production receipts and their traces agree.",flush=True)
    if args.emit:
        args.emit.mkdir()
        for name,code in {**prior,**new}.items():
            dest = args.emit/lengths.rebase.loans.proof.file(name)
            dest.parent.mkdir(exist_ok=True,parents=True)
            dest.write_text(code)
        (args.emit/"LoanForwardAudit.lean").write_text(audit)
        (args.emit/"LoanForwardDependencies.lean").write_text(sweep)
    if args.check_report:
        raw = args.check_report.read_bytes()
        check(sha256(raw).hexdigest()==PIN,"changed forwarding report")
        report = json.loads(raw)
        check(summaries.summary(inputs,report["replay"],report["assumptions"],report["dependencies"])==raw,
              "source, dependency, proof or observation changed")
        print("Reconstructed the sealed forwarding report without Lean or native tools.")
        return
    version = subprocess.check_output(["lean","--version"],text=True).strip()
    check(version.startswith("Lean (version 4.30.0,"),"requires Lean 4.30.0")
    with tempfile.TemporaryDirectory(prefix="forward-kernel-") as tmp:
        folder = Path(tmp).resolve()
        if args.checked_dependencies:
            machine.load_dependencies(folder,args.checked_dependencies,prior)
            print("Reusing previously checked dependencies.",flush=True)
        else:
            machine.replay(folder,prior,1)
        replay = machine.replay(folder,new,1)
        assumptions = machine.execute(folder,["--stdin"],audit)
        dependencies = machine.execute(folder,["--stdin"],sweep)
        lines = machine.execute(folder,["--stdin"],EVAL)
        check(len(lines)==1 and json.loads(lines[0])==observed_rows(packet),
              "Lean and interpreter disagree")
        print("All 1280 interpreter results agree with the Lean effect evaluator.")
    raw = summaries.summary(inputs,replay,assumptions,dependencies)
    with args.report.open("xb") as f:
        f.write(raw)
    print(assumptions[0],dependencies[0],"Report",sha256(raw).hexdigest())


if __name__=="__main__":
    main()
