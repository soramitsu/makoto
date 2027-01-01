"""Validate a dispatch and mixed-ownership evidence archive without executing saved code."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile

import compiler_execution as compiler
import dispatch_audit
import regenerated_tokens as gen
import decode_bodies
import top_control
import security_replay
import thumb_reset

HERE = Path(__file__).resolve().parent
S1 = HERE.parents[1]/"lean/audit/S1"
check, read, digest = gen.check, gen.read, gen.digest
S1_BASE = "92f958a03450a49cef492174f7e48eed487fd7d5a93d2eabdceb7096c4b4bbac"
SAIL = "762d64d21860df94961850fda0515c41a1e7704bb0f27509974b1bda4d5f01b7"
RETAIL = "e8c7e9551496f833c9121cdc7a0d30ef3a5d5ac1016d29338392240a8414c7a7"
CONTINUOUS = "771ef90c7629a6b54a26033dba8d4ce6f1bb594495ab6cbbabd3a080c065e7e6"
RAW = "f9211c64a888bb0a2f4238971d74ef53bdfa1298ce3d70fecff6da5f0719f6ad"
WRAPPER = "5be0f06235a052ef24652529a229745eec734bcbea896e600ee9fbc4fe6a3506"
COLLECTION = "6c6492edc3a21eafdd037d73134f2582644f3d0f7493f79a18620f27ccbcb519"
OBSERVED = "5de341ed7d0b1c60182850bf8fc113464d4e7fafcd02011284409150fe252fa4"
CLAIMS = "bb6dd15191ae12f1cdcca026d2c22ddf70926c412fa5d855c639d64f7fea7ca4"
COUNTER = "de0fb101e883e341f746fd3a2d1afeb6ba9f2058c274cce6e0a79fc9c8399394"


def verify_files(root):
    report = gen._reader("sail_archive", "files", root, HERE.parents[2])
    print(report.decode(), end="", flush=True)


def recorded(name, sha):
    """The committed file of this name with the recorded digest, whatever the checkout holds now."""
    def git(*args):
        return subprocess.run(["git", *args], cwd=HERE.parents[2], check=True, stdout=subprocess.PIPE).stdout
    rows = git("log", "--full-history", "-m", "--raw", "--no-abbrev", "--format=", "HEAD", "--", str(name))
    for blob in sorted({row.split()[3] for row in rows.decode().splitlines()}):
        if blob.strip("0"):
            data = git("cat-file", "blob", blob)
            if digest(data) == sha:
                return data
    check(False, "no revision has the recorded bytes of "+str(name))


def unpack(path, sha, folder):
    check(gen.file_sha(path)==sha,"wrong parent archive")
    with ZipFile(path) as z:
        roots={name.split("/")[0] for name in z.namelist()}
        check(len(roots)==1,"wrong root directory")
        z.extractall(folder)
    return folder/roots.pop()


def run(tool, *args):
    if tool.suffix == ".sh":
        shell = "bash" if tool.parent == S1.parent / "NativeProof" or tool in (
            S1 / "frame_replay.sh", S1 / "loan_counter.sh", S1 / "open_core.sh",
            S1 / "loan_machine.sh", S1 / "loan_counter_final.sh", S1 / "loan_counter_rebase.sh",
            S1 / "loan_nested_sparse.sh", S1 / "loan_trace.sh", S1 / "loan_lengths.sh",
            S1 / "loan_recognize.sh", S1 / "loan_loops_receipt.sh",
            S1 / "counter_matrices.sh", S1 / "counter.sh", S1 / "counter_goals.sh",
            S1 / "unified.sh", S1 / "aggregate.sh", S1 / "combined.sh") else "sh"
        cmd = [shell, tool, *args]
    else:
        cmd = [sys.executable, "-OBS", tool, *args]
    proc=subprocess.run(cmd,capture_output=True,text=True)
    check(proc.returncode==0,tool.name+"\n"+proc.stdout[-900:]+proc.stderr[-1800:])
    if tool.name == "loan_counter.sh":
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
    subprocess.run(["sh",HERE/"top_compare.sh","--raw",a,"--corrected",b,
                    "--output",output],check=True)
    check(output.read_bytes()==(root/"comparison.json").read_bytes(),"changed wrapper comparison")


CONDITION = "17725f185e75c6b107f038fbf706765039c3c93b6001756fcef12098bd8f5e37"


def record(mode, archive, *inputs, extra=()):
    dispatch_audit.invoke("wrapper_records", [mode, archive, *extra], *inputs)


def depth_readers(archive, local, mode):
    dispatch_audit.invoke("wrapper_depth", [mode, local/"top_depth.json", archive, local])


def reader_files(mode, archive, files, *inputs):
    record(mode, archive, files, *inputs, extra=(HERE, HERE/"wrapper_records/readers.json"))


def condition(packet, archive):
    """Regenerate the statement trees, predicate tables and 224 reset claims."""
    import thumb_condition as audit
    saved = read(archive/"report.json", 4 << 20, CONDITION)
    record("flat", archive, saved)
    depth_readers(archive, HERE, "control-archive")
    reader_files("readers", archive, json.loads(saved)["files"], audit.SCRIPTS)
    arm = packet/"inputs/new/arm-v9.4-a/src"
    sources = {name: audit.ARM_INPUTS[name] for name in ("fetch.sail", "v8_base.sail", "instrs32.sail")}
    fetch, base, instr = (audit.checked(arm/name, pin).decode() for name, pin in sources.items())
    model = audit.checked(packet/"toolchain/arm-v9.4-a/armv9.c", audit.MODEL)
    c = {name: model[span].decode() for symbol, span in audit.c_index(model).items()
         if (name := symbol[1:]) in audit.C_NAMES}
    abi = audit.abi(model)
    del model
    setup, links = audit.setup(fetch, c)
    tables = audit.values(fetch, base, instr, c)
    fields = audit.dispatch(instr, c["__DecodeT16"])
    rows = audit.checked(archive/"observations.txt", audit.OBSERVED)
    record("condition", archive, saved, dict(
        abi=abi, c=c, setup=setup, observed=audit.certificate(tables, rows), claims=audit.THEOREMS,
        native=dict(model=audit.MODEL, runtime=audit.NEW_RUNTIME),
        mutations=audit.controls(fetch, base, instr, c, setup),
        bindings=dict(sources=sources, fetch_links=links, dispatch=fields, tables=tables)))
    print("Regenerated 224 reset claims and the two condition tables from the pinned inputs.")


def variant(packet, archive, model):
    """Re-run the independent wrapper readers, without executing any archived code."""
    import top_variant as v
    saved = read(archive/"report.json", 4 << 20, dispatch_audit.VARIANT)
    record("tree", archive, saved)
    code = v.checked(model, v.FIXED)
    index = v.original.c_index(code)
    arm = packet/"inputs/new/arm-v9.4-a"
    with TemporaryDirectory(prefix="top-variant-") as name:
        root = Path(name)
        v.prepare(archive, root)
        depth_readers(archive, root, "variant-archive")
        record("prepared", archive, extra=(root,))
        v.copy_classes(root)
        record("class-readers", archive, json.loads(saved)["files"],
               extra=(root, HERE/"wrapper_records/readers.json"))
        runtime = root/"lib"
        gen.stage_library(packet/"inputs/releases/sail-0.19.tbz", runtime)
        for file, pin in v.original.NEW_RUNTIME.items():
            v.checked(runtime/file, pin)
        s, helpers, prelude = v.source_inputs(arm, runtime)
        c, more, signatures = v.c_inputs(code, index, prelude)
        arithmetic, trees, stats = v.recover(s, c, more)
        base = v.checked(arm/"src/v8_base.sail", v.original.SOURCES["v8_base.sail"]).decode()
        tags = v.class_tags(base, code, code[index["zUnreachable"]].decode())
        classes = v.classifiers(helpers, more, tags)
        storage = v.scratch(code, c, more)
        edits, bad = v.controls(c, more, arithmetic, trees, classes, tags)
        instrumented = root/"top_model.c"
        patches = v.original.render_probe(code, index, signatures, instrumented, repaired=True)
        patches["header"] = v.replace_one((v.HERE/"top_probe.h").read_text(), r"int main\(void\)",
                                          "static int wrapper_probe(void)") + '\n#include "top_variant_probe.h"\n'
        native = dict(runtime=v.original.NEW_RUNTIME, instrumented=gen.file_sha(instrumented))
    probe, events = v.original.probe_witnesses(v.checked(archive/"native.txt", v.TRACE).decode(), repaired=True)
    probe = probe.replace("import TopDepth", "import TopVariant").replace("inspect corrected ", "inspect patched ")
    bad["BadPayload"] = v.original.wrong_payload(probe)
    witness, cases = v.witnesses(v.checked(archive/"live.txt", v.WIDTH_TRACE).decode())
    record("variant", archive, saved, dict(
        provenance=dict(model=v.FIXED, compiler_patch=v.PATCH, definitions_indexed=len(index)),
        sail=s | helpers, c={"z"+name: body for name, body in c.items()} | more,
        bindings=dict(statistics=stats, signatures=signatures, scratch=storage, predicates=v.PREDICATES),
        arithmetic=arithmetic, trees=trees, classes=dict(tags=tags, classifiers=classes), edits=edits,
        emission=v.render(arithmetic, trees["sail"], trees["c"], classes), native=native, patches=patches,
        probe=probe, live=witness, modules=bad, negative=list(bad), claims=v.CLAIMS + events + cases))
    print("Reconstructed both wrapper trees, width and class helpers, native instrumentation and claims.")


def resets(packet, root):
    collection=root/"collection"
    audit=root/"audit"
    artifact(collection,COLLECTION,"collection.json")
    report=artifact(audit,OBSERVED)
    check(report["collection"]==COLLECTION and report["trace"]==thumb_reset.TRACE_PINS,"reset inputs")
    depth_readers(audit, HERE, "control-archive")
    reader_files("audit", audit, report["files"])
    raw=thumb_reset.checked(packet/"toolchain/arm-v9.4-a/armv9.c",thumb_reset.MODEL)
    models,first,second,sites=thumb_reset.versions(raw)
    check((collection/"wrapper.patch").read_text()==first and (collection/"width.patch").read_text()==second
          and json.loads((collection/"sites.json").read_bytes())==sites,"changed patches")
    _,inputs=thumb_reset.width_proof(models,collection)
    check((audit/"ThumbCases.lean").read_text()==inputs["cases"],"reset goals")
    check(json.loads((audit/"differences.json").read_bytes())==inputs["differences"],
          "different reset observations")
    print("Matched all reset observations and proof inputs.",flush=True)


CORRECTED = "339eb3f8ad2642b86ad97de1a2c0cf11e6ed4f4f295b17d0bd137fb2a898be68"


def observations(packet, root, profile, identity):
    original = (packet/"native/continuous/build.json").read_bytes()
    build = json.loads((root/"build.json").read_bytes())
    variant = profile,identity
    compiler.view("prepare",original,build["inputs"],variant=variant)
    if profile=="corrected":
        read(root/"build.json",1<<20,CORRECTED)
        check(build["patch"]==gen.file_sha(root.parent/"thumb/collection/wrapper.patch"),
              "different correction")
    expected = (packet/"native/continuous/report.json").read_bytes()
    report = compiler.view("saved",expected,(root/"report.json").read_bytes(),variant=variant)
    print("Matched",report["steps"],"retirements on",profile,flush=True)
    return build


COMPILERS = {
    "fixed":"0b510e5a82aa981d227a6c7a29a1afdfb8db8d9274608e3d90cc5ed77fa0ba3e",
    "no-fold":"2f8e0e2b27e8a3ca2e9a88fb7e422b8e020c4fb20893839c8bbe4630cb40dd71",
}


def compiler_digest(folder):
    pins = {p.relative_to(folder).as_posix():gen.file_sha(p)
            for p in folder.rglob("*") if p.is_file()}
    return digest(json.dumps(pins,sort_keys=True).encode())


def select(packet, root, code, profile):
    """Reconstruct every generated proof input and exact native request list."""
    compiler.selection(packet,code,root/"dispatch",
                       archive=root/"compiler"/profile/"dispatch.json")


def qualify(packet, root, profile):
    folder=root/"compiler"/profile
    check(compiler_digest(folder)==COMPILERS[profile],"unexpected "+profile+" compiler files")
    code,sha=compiler.certify(packet,folder,root/"compiler/reads",profile)
    build=observations(packet,folder,profile,sha)
    f=folder/"thumb"
    data=read(f/"observations.json",1<<20,thumb_reset.TRACE_PINS["extended"])
    traces=json.loads(data)
    check(json.loads((f/"report.json").read_bytes())==
          dict(source=sha,object=build["object_sha256"],trace=digest(data),profiles=["extended"],
               trials=len(traces),fields=len(thumb_reset.FIELDS),steps=sum(len(r)-1 for r in traces.values())),
          "unexpected reset results")
    raw=code.read_bytes()
    if profile=="no-fold":
        with decode_bodies.nofold_control(packet,raw):
            check(decode_bodies.nofold_active(),"inactive control")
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
    run(HERE/"terminal_boot.py","--matrix","--packet",packet,"--condition",root/"thumb/condition",
        "--profile",profile,"--archive",folder)


def s1(bundle, root):
    combined=root/"combined"
    both=["--bundle",bundle,"--combined",combined]
    release=json.loads(read(root/"repeated.json",1<<20,COUNTER))
    check(json.loads(run(S1/"loan_counter.sh",combined,"--trace",root/"rust.json")) ==
          {k:v for k,v in release.items() if k!="refused"},"wrong observed executions")
    run(S1/"loan_machine.sh",*both,"--check-report",root/"machine/loan-machine.json","--mutations")
    prior=json.loads(read(root/"claims/report.json",1<<20,CLAIMS))
    check(gen.file_sha(root/"claims/LoanCounterClaims.lean")==prior["modules"]["LoanCounterClaims"],
          "statement transport mismatch")
    run(S1/"loan_counter_final.sh","--stage","direct",*both,"--trace",root/"rust.json","--archive",root/"loop")
    run(S1/"loan_counter_final.sh","--stage","control",*both,"--trace",root/"rust.json","--archive",root/"control")
    run(S1/"loan_counter_final.sh","--stage","nested",*both,"--nested",root/"nested","--trace",root/"nested-rust.json",
        "--archive",root/"nested-proof")
    prefix=root/"rebase/observed.json.gz"
    suffix=root/"weights/observed.json.gz"
    run(S1/"loan_counter_rebase.sh",*both,"--observed",prefix,"--check-report",root/"rebase/report.json")
    run(S1/"loan_counter_rebase.sh","--stage=weights",*both,"--rebase-observed",prefix,"--observed",suffix,
        "--check-report",root/"weights/report.json")
    run(S1/"loan_counter_rebase.sh","--stage=vacancy",*both,"--observed",suffix,"--rebase-observed",prefix,
        "--check-report",root/"vacancy/report.json")
    run(S1/"loan_counter_rebase.sh","--stage=inner",*both,"--observed",suffix,"--rebase-observed",prefix,
        "--check-report",root/"inner/report.json")
    run(S1/"loan_counter_final.sh",*both,"--rebase",prefix,"--weights",suffix,"--archive",root/"final")
    run(S1/"loan_nested_sparse.sh","--stage","claims","--bundle",bundle,"--nested",root/"nested",
        "--observed",root/"nested-observed.json.gz","--archive",root/"nested-claims")
    run(S1/"loan_nested_sparse.sh","--stage","binding",*both,"--nested",root/"nested",
        "--observed",root/"nested-observed.json.gz","--archive",root/"binding")
    run(S1/"loan_trace.sh",*both,"--trace",root/"rust.json","--rebase",prefix,"--weights",suffix,
        "--nested",root/"nested","--nested-trace",root/"nested-rust.json","--archive",root/"traced")
    for stage,target in (("order","ordered"),("frame","frame")):
        run(S1/"loan_trace.sh","--stage="+stage,*both,"--rebase",prefix,"--weights",suffix,
            "--nested",root/"nested","--archive",root/target)

    run(S1/"loan_lengths.sh","--bundle",bundle,"--artifacts",root,"--check-report",root/"lengths/report.json")
    run(S1/"loan_lengths.sh","--summaries","--bundle",bundle,"--artifacts",root,"--check-report",root/"summaries/report.json")
    run(S1/"loan_nested_sparse.sh","--stage","flow","--bundle",bundle,"--dispatch",root,"--archive",root/"flow")
    run(S1/"loan_nested_sparse.sh","--bundle",bundle,"--dispatch",root,"--archive",root/"sparse")
    run(S1/"loan_lengths.sh","--forward","--bundle",bundle,"--artifacts",root,"--check-report",root/"forward/report.json")
    run(S1/"loan_recognize.sh","--canonical","--bundle",bundle,"--dispatch",root,"--archive",root/"canonical")
    run(S1/"loan_recognize.sh","--frames","--bundle",bundle,"--dispatch",root,"--archive",root/"canonical-frames")
    run(S1/"loan_recognize.sh","--rules","--bundle",bundle,"--dispatch",root,"--archive",root/"canonical-rules")
    run(S1/"loan_recognize.sh","--bundle",bundle,"--dispatch",root,"--archive",root/"recognize")
    run(S1/"loan_trace.sh","--stage=cold","--bundle",bundle,"--dispatch",root,"--archive",root/"cold","--controls")


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("packet",type=Path)
    p.add_argument("--recordings",type=Path)
    one = p.add_mutually_exclusive_group()
    one.add_argument("--condition", type=Path, help="regenerate a recorded T16 condition archive")
    one.add_argument("--variant", type=Path, help="regenerate a recorded wrapper variant")
    p.add_argument("--model", type=Path, help="fixed Arm C model for --variant")
    args=p.parse_args()
    if bool(args.variant) != bool(args.model):
        p.error("use --model with --variant")
    if args.recordings and (args.condition or args.variant):
        p.error("--recordings requires a full packet")
    root=args.packet.resolve()
    if args.condition:
        return condition(root, args.condition)
    if args.variant:
        return variant(root, args.variant, args.model)
    verify_files(root)
    a=root/"arm64"
    with TemporaryDirectory(prefix="dispatch-audit-") as tmp:
        work=Path(tmp)
        old=unpack(root/"base.zip",SAIL,work)
        earlier=unpack(old/"base.zip",S1_BASE,work)
        gen._reader("sail_archive", "generation", old/"toolchain")
        wrappers(a/"wrappers",work)
        resets(old,a/"thumb")
        condition(old, a/"thumb/condition")
        security_replay.verify(security_replay.load(a/"security/arm-security"))
        run(HERE/"runtime_reads.sh","--packet",old,"--archive",a/"compiler/reads")
        run(HERE/"dispatch_audit.py",old,"--archive",a/"dispatch")
        read(a/"retail/report.json",1<<20,RETAIL)
        run(HERE/"dispatch_audit.py","--retail","--bundle",earlier,"--packet",old,
            "--dispatch",a/"dispatch","--archive",a/"retail")
        observations(old,a/"corrected","corrected",top_control.DERIVED)
        read(a/"continuous.json",1<<20,CONTINUOUS)
        if args.recordings:
            run(HERE/"recording_identity.sh","--recordings",args.recordings,"--verify",a/"continuous.json")
        for profile in COMPILERS:
            qualify(old,a,profile)
        variant(old, a/"compiler/variant", a/"compiler/fixed/arm-v9.4-a/c/armv9.c")
        c=a/"compiler"
        run(HERE/"dispatch_audit.py","--reset-faults","--packet",old,"--reference",a/"thumb/collection",
            "--model",c/"fixed/arm-v9.4-a/c/armv9.c","--build",c/"fixed/build.json",
            "--archive",c/"pending")
        run(HERE/"dispatch_audit.py","--linked","--dispatch",a/"dispatch","--wrappers",c/"variant",
            "--selection",c/"fixed/dispatch.json","--pending",c/"pending","--archive",c/"linked")
        run(HERE/"dispatch_audit.py","--signatures","--packet",old,"--model",c/"fixed/arm-v9.4-a/c/armv9.c",
            "--archive",c/"formals")
        run(HERE/"dispatch_audit.py","--bindings","--packet",old,"--arm",a,"--selection",c/"fixed/dispatch.json",
            "--formals",c/"formals/formals.json","--archive",c/"bindings")
        run(HERE/"terminal_boot.py","--edges","--packet",old,"--model",c/"fixed/arm-v9.4-a/c/armv9.c",
            "--formals",c/"formals/formals.json","--archive",c/"edges")
        run(HERE/"operand_proofs.py","--run-formals","--packet",old,
            "--model",c/"fixed/arm-v9.4-a/c/armv9.c",
            "--archive",c/"execution-formals")
        run(HERE/"terminal_boot.py","--calls","--packet",old,"--arm",a,"--archive",c/"terminal")
        run(HERE/"terminal_boot.py","--packet",old,"--arm",a,"--archive",c/"terminal-boot")
        run(HERE/"terminal_boot.py","--retry","--packet",old,"--arm",a,"--archive",c/"retry")
        s1(old/"s1",root/"s1")
    print("Validated recorded data and regenerated inputs. No native executable or kernel run.")


if __name__=="__main__":
    main()
