"""Validate a dispatch and mixed-ownership evidence archive without executing saved code."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile

import compiler_execution as compiler
import dispatch_audit as audit
import regenerate_sail as gen
import nofold_helpers
import top_correction
import regenerated_archive as base
import security_replay
import thumb_audit as thumb
import thumb_reset

HERE = Path(__file__).resolve().parent
S1 = HERE.parents[1]/"lean/audit/S1"
check, read = gen.pin.check, gen.pin.read
SAIL = "762d64d21860df94961850fda0515c41a1e7704bb0f27509974b1bda4d5f01b7"
RETAIL = "e8c7e9551496f833c9121cdc7a0d30ef3a5d5ac1016d29338392240a8414c7a7"
CONTINUOUS = "771ef90c7629a6b54a26033dba8d4ce6f1bb594495ab6cbbabd3a080c065e7e6"
RAW = "f9211c64a888bb0a2f4238971d74ef53bdfa1298ce3d70fecff6da5f0719f6ad"
WRAPPER = "5be0f06235a052ef24652529a229745eec734bcbea896e600ee9fbc4fe6a3506"
COLLECTION = "6c6492edc3a21eafdd037d73134f2582644f3d0f7493f79a18620f27ccbcb519"
OBSERVED = "5de341ed7d0b1c60182850bf8fc113464d4e7fafcd02011284409150fe252fa4"
CLAIMS = "bb6dd15191ae12f1cdcca026d2c22ddf70926c412fa5d855c639d64f7fea7ca4"
COUNTER = "de0fb101e883e341f746fd3a2d1afeb6ba9f2058c274cce6e0a79fc9c8399394"


def unpack(path, sha, folder):
    check(gen.file_sha(path)==sha,"wrong parent archive")
    with ZipFile(path) as z:
        roots={name.split("/")[0] for name in z.namelist()}
        check(len(roots)==1,"wrong root directory")
        z.extractall(folder)
    return folder/roots.pop()


def run(tool, *args):
    cmd=[sys.executable,"-OBS",tool,*args]
    proc=subprocess.run(cmd,capture_output=True,text=True)
    check(proc.returncode==0,tool.name+"\n"+proc.stdout[-900:]+proc.stderr[-1800:])
    if tool.name == "loan_counter.py":
        print(tool.name,json.loads(proc.stdout)["interpreter"],flush=True)
    else:
        print(tool.name,proc.stdout.strip().splitlines()[-1],flush=True)
    return proc.stdout


def artifact(folder, sha, report="report.json"):
    doc=json.loads(read(folder/report,2<<20,sha))
    for item,pin in doc["files"].items():
        check(Path(item).name==item and gen.file_sha(folder/item)==pin,"changed case file "+item)
    return doc


def wrappers(root, work):
    a,b=root/"final-raw",root/"final-corrected"
    artifact(a,RAW)
    artifact(b,WRAPPER)
    output=work/"comparison.json"
    subprocess.run([sys.executable,"-OBS",HERE/"top_compare.py","--raw",a,"--corrected",b,
                    "--output",output],check=True)
    check(output.read_bytes()==(root/"comparison.json").read_bytes(),"changed wrapper comparison")


def resets(packet, root):
    collection=root/"collection"
    audit=root/"audit"
    artifact(collection,COLLECTION,"collection.json")
    report=artifact(audit,OBSERVED)
    check(report["collection"]==COLLECTION and report["trace"]==thumb.TRACE_PINS,"reset inputs")
    for name in report["files"]:
        if name.endswith((".py",".c")) or name=="ThumbWidth.lean":
            check((HERE/name).read_bytes()==(audit/name).read_bytes(),"changed reader "+name)
    raw=thumb.checked(packet/"toolchain/arm-v9.4-a/armv9.c",thumb.MODEL)
    models,first,second,sites=thumb.versions(raw)
    check((collection/"wrapper.patch").read_text()==first and (collection/"width.patch").read_text()==second
          and json.loads((collection/"sites.json").read_bytes())==sites,"changed patches")
    check({name:thumb.read_plan(v) for name,v in models.items()}==thumb.EXPECT,"width consumers")
    traces={k:json.loads(thumb.checked(collection/(k+".json"),v)) for k,v in thumb.TRACE_PINS.items()}
    check((audit/"ThumbCases.lean").read_text()==thumb.proof(traces,thumb.EXPECT)[0],"reset goals")
    check(json.loads((audit/"differences.json").read_bytes()) ==
          json.loads(json.dumps(thumb.comparison(traces))),"different reset observations")
    print("Matched all reset observations and proof inputs.",flush=True)


CORRECTED = "339eb3f8ad2642b86ad97de1a2c0cf11e6ed4f4f295b17d0bd137fb2a898be68"


def observations(packet, root, profile, identity):
    original=json.loads((packet/"native/continuous/build.json").read_bytes())["inputs"]
    build=json.loads((root/"build.json").read_bytes())
    check(build["inputs"]=={**original,"armv9.c":identity},"different native build inputs")
    report=json.loads((packet/"native/continuous/report.json").read_bytes())
    if profile=="corrected":
        report["parent_sha256"]=report["model_sha256"]
        read(root/"build.json",1<<20,CORRECTED)
        check(build["patch"]==gen.file_sha(root.parent/"thumb/collection/wrapper.patch"),
              "different correction")
    else:
        for key in ("runtime_sources","observation_sources"):
            del report[key]
    report.update(profile=profile,model_sha256=identity)
    check(json.loads((root/"report.json").read_bytes())==report,"different "+profile+" execution")
    print("Matched",report["steps"],"retirements on",profile,flush=True)
    return build


COMPILERS = {
    "fixed":"0b510e5a82aa981d227a6c7a29a1afdfb8db8d9274608e3d90cc5ed77fa0ba3e",
    "no-fold":"2f8e0e2b27e8a3ca2e9a88fb7e422b8e020c4fb20893839c8bbe4630cb40dd71",
}


def compiler_digest(folder):
    pins = {p.relative_to(folder).as_posix():gen.file_sha(p)
            for p in folder.rglob("*") if p.is_file()}
    return gen.digest(json.dumps(pins,sort_keys=True).encode())


def select(packet, root, code, profile):
    """Reconstruct every generated proof input and exact native request list."""
    orig=json.loads(read(root/"dispatch/report.json",2<<20,audit.REPORT))
    src=audit.dispatch_source.read(packet/"inputs/new/arm-v9.4-a")
    emitted=audit.dispatch_c.read(code)
    stats=audit.dispatch_checks.compare(src,emitted)
    check(stats==orig["dispatch"],"changed calls")
    files=audit.dispatch_proof.modules(src,emitted)
    files["DispatchClassification"]=audit.dispatch_proof.classification(src[0])
    modules={k:gen.digest(v.encode()) for k,v in files.items()}
    check(len(files)==67 and all(orig["modules"][k]==v for k,v in modules.items()),"dispatch inputs")
    harness=gen.digest(audit.dispatch_probe.harness(code,emitted[4],src[0]))
    request,response,report=audit.dispatch_probe.expected(src,emitted[3])
    probe=dict(report,harness=harness,requests=gen.digest(request),responses=gen.digest(response))
    check(probe=={**orig["probe"],"harness":harness},"different native cases")
    saved=json.loads((root/"compiler"/profile/"dispatch.json").read_bytes())
    check(saved==dict(model=gen.digest(code),modules=modules,dispatch=stats,probe=probe),
          "wrong dispatch report")


def qualify(packet, root, profile):
    folder=root/"compiler"/profile
    check(compiler_digest(folder)==COMPILERS[profile],"unexpected "+profile+" compiler files")
    code,sha=compiler.certify(packet,folder,root/"compiler/reads",profile)
    build=observations(packet,folder,profile,sha)
    f=folder/"thumb"
    data=read(f/"observations.json",1<<20,thumb_reset.TRACE_PINS["extended"])
    traces=json.loads(data)
    check(json.loads((f/"report.json").read_bytes())==
          dict(source=sha,object=build["object_sha256"],trace=gen.digest(data),profiles=["extended"],
               trials=len(traces),fields=len(thumb_reset.FIELDS),steps=sum(len(r)-1 for r in traces.values())),
          "unexpected reset results")
    raw=code.read_bytes()
    if profile=="no-fold":
        with nofold_helpers.control(packet,raw):
            check(nofold_helpers.enabled(),"inactive control")
    select(packet,root,raw,profile)
    exports=json.loads((packet/"arm64/handler-new.json").read_bytes())["exports"]
    handlers=json.loads((folder/"handlers.json").read_bytes())
    check(handlers["model"]==sha and handlers["exports"]==exports,"different instruction proofs")
    totals={"fixed":(1194,489),"no-fold":(1214,509)}[profile]
    check(handlers["scratch"]["static_cells"]==dict(zip(("sail_int","lbits"),totals,strict=True))
          and handlers["scratch"]["distinct_requests"]==808 and
          handlers["predicates"]==288 and handlers["transfers"]==2560,
          "different static storage or memory checks")
    print("Matched",profile,"emission, proofs and boot cases.",flush=True)
    run(HERE/"thumb_matrix.py","--packet",packet,"--condition",root/"thumb/condition",
        "--profile",profile,"--archive",folder)


def s1(bundle, root):
    combined=root/"combined"
    both=["--bundle",bundle,"--combined",combined]
    release=json.loads(read(root/"repeated.json",1<<20,COUNTER))
    check(json.loads(run(S1/"loan_counter.py",combined,"--trace",root/"rust.json")) ==
          {k:v for k,v in release.items() if k!="refused"},"wrong observed executions")
    run(S1/"loan_machine.py",*both,"--check-report",root/"machine/loan-machine.json","--mutations")
    prior=json.loads(read(root/"claims/report.json",1<<20,CLAIMS))
    check(gen.file_sha(root/"claims/LoanCounterClaims.lean")==prior["modules"]["LoanCounterClaims"],
          "statement transport mismatch")
    run(S1/"loan_counter_final.py","--stage","direct",*both,"--trace",root/"rust.json","--archive",root/"loop")
    run(S1/"loan_counter_final.py","--stage","control",*both,"--trace",root/"rust.json","--archive",root/"control")
    run(S1/"loan_counter_final.py","--stage","nested",*both,"--nested",root/"nested","--trace",root/"nested-rust.json",
        "--archive",root/"nested-proof")
    prefix=root/"rebase/observed.json.gz"
    suffix=root/"weights/observed.json.gz"
    run(S1/"loan_counter_rebase.py",*both,"--observed",prefix,"--check-report",root/"rebase/report.json")
    run(S1/"loan_counter_rebase.py","--stage=weights",*both,"--rebase-observed",prefix,"--observed",suffix,
        "--check-report",root/"weights/report.json")
    run(S1/"loan_counter_rebase.py","--stage=vacancy",*both,"--observed",suffix,"--rebase-observed",prefix,
        "--check-report",root/"vacancy/report.json")
    run(S1/"loan_counter_rebase.py","--stage=inner",*both,"--observed",suffix,"--rebase-observed",prefix,
        "--check-report",root/"inner/report.json")
    run(S1/"loan_counter_final.py",*both,"--rebase",prefix,"--weights",suffix,"--archive",root/"final")
    run(S1/"loan_nested_sparse.py","--stage","claims","--bundle",bundle,"--nested",root/"nested",
        "--observed",root/"nested-observed.json.gz","--archive",root/"nested-claims")
    run(S1/"loan_nested_sparse.py","--stage","binding",*both,"--nested",root/"nested",
        "--observed",root/"nested-observed.json.gz","--archive",root/"binding")
    run(S1/"loan_trace.py",*both,"--trace",root/"rust.json","--rebase",prefix,"--weights",suffix,
        "--nested",root/"nested","--nested-trace",root/"nested-rust.json","--archive",root/"traced")
    for stage,target in (("order","ordered"),("frame","frame")):
        run(S1/"loan_trace.py","--stage="+stage,*both,"--rebase",prefix,"--weights",suffix,
            "--nested",root/"nested","--archive",root/target)

    run(S1/"loan_lengths.py","--bundle",bundle,"--artifacts",root,"--check-report",root/"lengths/report.json")
    run(S1/"loan_lengths.py","--summaries","--bundle",bundle,"--artifacts",root,"--check-report",root/"summaries/report.json")
    run(S1/"loan_nested_sparse.py","--stage","flow","--bundle",bundle,"--dispatch",root,"--archive",root/"flow")
    run(S1/"loan_nested_sparse.py","--bundle",bundle,"--dispatch",root,"--archive",root/"sparse")
    run(S1/"loan_lengths.py","--forward","--bundle",bundle,"--artifacts",root,"--check-report",root/"forward/report.json")
    run(S1/"loan_recognize.py","--canonical","--bundle",bundle,"--dispatch",root,"--archive",root/"canonical")
    run(S1/"loan_recognize.py","--frames","--bundle",bundle,"--dispatch",root,"--archive",root/"canonical-frames")
    run(S1/"loan_recognize.py","--rules","--bundle",bundle,"--dispatch",root,"--archive",root/"canonical-rules")
    run(S1/"loan_recognize.py","--bundle",bundle,"--dispatch",root,"--archive",root/"recognize")
    run(S1/"loan_trace.py","--stage=cold","--bundle",bundle,"--dispatch",root,"--archive",root/"cold","--controls")


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("packet",type=Path)
    p.add_argument("--recordings",type=Path)
    args=p.parse_args()
    root=args.packet.resolve()
    base.verify_files(root)
    a=root/"arm64"
    with TemporaryDirectory(prefix="dispatch-audit-") as tmp:
        work=Path(tmp)
        old=unpack(root/"base.zip",SAIL,work)
        earlier=unpack(old/"base.zip",base.BASE,work)
        base.generation(old/"toolchain")
        wrappers(a/"wrappers",work)
        resets(old,a/"thumb")
        run(HERE/"thumb_condition_archive.py","--packet",old,"--archive",a/"thumb/condition")
        security_replay.verify(security_replay.load(a/"security/arm-security"))
        run(HERE/"runtime_reads.py","--packet",old,"--archive",a/"compiler/reads")
        run(HERE/"dispatch_audit.py",old,"--archive",a/"dispatch")
        read(a/"retail/report.json",1<<20,RETAIL)
        run(HERE/"dispatch_retail.py","--bundle",earlier,"--packet",old,
            "--dispatch",a/"dispatch","--archive",a/"retail")
        observations(old,a/"corrected","corrected",top_correction.DERIVED)
        read(a/"continuous.json",1<<20,CONTINUOUS)
        if args.recordings:
            run(HERE/"recording_identity.py","--recordings",args.recordings,"--verify",a/"continuous.json")
        for profile in COMPILERS:
            qualify(old,a,profile)
        run(HERE/"top_variant_archive.py","--packet",old,"--archive",a/"compiler/variant",
            "--model",a/"compiler/fixed/arm-v9.4-a/c/armv9.c")
        c=a/"compiler"
        run(HERE/"dispatch_pending.py","--packet",old,"--reference",a/"thumb/collection",
            "--model",c/"fixed/arm-v9.4-a/c/armv9.c","--build",c/"fixed/build.json",
            "--archive",c/"pending")
        run(HERE/"dispatch_linked.py","--dispatch",a/"dispatch","--wrappers",c/"variant",
            "--selection",c/"fixed/dispatch.json","--pending",c/"pending","--archive",c/"linked")
        run(HERE/"dispatch_formals.py","--packet",old,"--model",c/"fixed/arm-v9.4-a/c/armv9.c",
            "--archive",c/"formals")
        run(HERE/"dispatch_bindings.py","--packet",old,"--arm",a,"--selection",c/"fixed/dispatch.json",
            "--formals",c/"formals/formals.json","--archive",c/"bindings")
        run(HERE/"execution_edges.py","--packet",old,"--model",c/"fixed/arm-v9.4-a/c/armv9.c",
            "--formals",c/"formals/formals.json","--archive",c/"edges")
        run(HERE/"execution_formals.py","--packet",old,"--model",c/"fixed/arm-v9.4-a/c/armv9.c",
            "--archive",c/"execution-formals")
        run(HERE/"terminal_calls.py","--packet",old,"--arm",a,"--archive",c/"terminal")
        run(HERE/"terminal_boot.py","--packet",old,"--arm",a,"--archive",c/"terminal-boot")
        run(HERE/"terminal_retry.py","--packet",old,"--arm",a,"--archive",c/"retry")
        s1(old/"s1",root/"s1")
    print("Validated recorded data and regenerated inputs. No native executable or kernel run.")


if __name__=="__main__":
    main()
