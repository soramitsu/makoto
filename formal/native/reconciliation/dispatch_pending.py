"""Stop at the unmatched instruction catch on a complete reset path."""
import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess

import dispatch_audit as audit
import regenerate_sail as gen
import thumb_reset as reset

check,digest,read=audit.check,audit.digest,audit.pin.read
HERE=Path(__file__).resolve().parent
SITE=audit.top_correction.RETHROW.encode()
COPY=b"""
    unit zgsz3250223;
    zgsz3250223 = zgsz3250207;"""
TRAP=b"""
    if (!have_exception || current_exception->kind != Kind_zError_ConstrainedUnpredictable)
      abort();
    gmp_printf("unmatched constrained %llu %u %llu %Zd\\n",
               (unsigned long long)z_PC, (unsigned)z__ThisInstrEnc,
               (unsigned long long)z__ThisInstr, zSEE);
    fflush(stdout);
    _Exit(86);"""


def marked(raw):
    check(raw.count(SITE+COPY)==1,"wrong unmatched exit site")
    label=b"\n  post_exception_handlers_154092: ;"
    point=raw.index(SITE)+SITE.index(label)
    check(raw[point-len(b"have_exception = true;"):point]==b"have_exception = true;","wrong exit")
    return raw[:point]+TRAP+raw[point:]


def inputs(packet):
    src=audit.dispatch_source.read(packet/"inputs/new/arm-v9.4-a")
    req,res,_=audit.dispatch_probe.expected(src,set())
    observations={}
    for q,r in zip(req.splitlines(),res.splitlines(),strict=True):
        entry,word,see,injected=map(int,q.split())
        if see!=-1 or not r.startswith(b"C "):
            continue
        kind,location,tag=r.decode().split()
        isa=audit.dispatch_probe.ENTRIES[entry]
        check(isa in ("A32","T32") and not injected and kind=="C","unexpected issuer")
        thumb=int(isa=="T32")
        lo,hi=word&65535,word>>16
        key=f"{isa}-{word:08x}"
        observations[key]=dict(isa=isa,word=word,tag=int(tag),location=location,
                               ram=[1,thumb,hi,lo] if thumb else [1,thumb,lo,hi])
    check(Counter(v["isa"] for v in observations.values())=={"A32":17,"T32":6},"case count")
    return observations


def collect(packet,work,gmp,clang):
    work.mkdir()
    raw=read(packet/"toolchain/arm-v9.4-a/armv9.c",512<<20,audit.MODEL)
    model=marked(raw)
    (work/"armv9.c").write_bytes(model)
    (work/"thumb_abi.h").write_text(reset.abi(raw))
    (work/"thumb_machine.c").write_bytes((HERE/"thumb_machine.c").read_bytes())
    gen.stage_library(packet/"inputs/releases/sail-0.19.tbz",work/"lib")
    for filename,pin in reset.NEW_RUNTIME.items():
        (work/filename).write_bytes(reset.checked(work/"lib"/filename,pin))
    names=["thumb_machine.c","elf.c","rts.c","sail.c","sail_failure.c","sail_config.c","cJSON.c"]
    compiler=str(clang.resolve())
    flags=[compiler,"-O0","-DHAVE_SETCONFIG","-I",str(gmp/"include")]
    subprocess.run(flags+["-w","-Dmain=armv9main","-c","armv9.c"],cwd=work,check=True)
    subprocess.run(flags+[*names,"armv9.o","-L",str(gmp/"lib"),"-lgmp","-lz","-o","machine"],
                   cwd=work,check=True)
    cases=inputs(packet)
    for key,value in cases.items():
        r=subprocess.run([work/"machine",*map(str,value["ram"])],cwd=work,
                         capture_output=True,timeout=60)
        print(key,r.returncode,r.stdout.splitlines()[-1][-100:],flush=True)
        check(not r.stderr and r.returncode==86,"wrong trap "+key)
        value["stdout"]=r.stdout.decode()
    reset.write_json(work/"traces.json",cases)
    reset.write_json(work/"build.json",dict(model=digest(model),inputs=reset.NEW_RUNTIME,
        compiler=subprocess.check_output([compiler,"--version"],text=True).splitlines()[0],
        object=gen.file_sha(work/"armv9.o"),program=gen.file_sha(work/"machine")))


def fixed_sources(model):
    start=model.index(b"enum kind_zexception {")
    end=model.index(b"\n};",model.index(b"struct zexception {",start))+3
    abi=reset.abi(model)+model[start:end].decode()+"\nextern struct zexception *current_exception;\n"
    check(b"struct zexception *current_exception = NULL;" in model,"missing exception state")
    code=(HERE/"thumb_machine.c").read_text()
    before="    if (have_exception)\n        return 4;"
    after=r"""    if (!have_exception || current_exception->kind != Kind_zError_ConstrainedUnpredictable)
        return 4;
    gmp_printf("escaped constrained %llu %u %llu %Zd\n",
               (unsigned long long)z_PC, (unsigned)z__ThisInstrEnc,
               (unsigned long long)z__ThisInstr, zSEE);
    return 0;"""
    check(code.count(before)==1,"missing final catch check")
    return abi,code.replace(before,after)


def repaired(packet,work,gmp,clang,model,obj):
    work.mkdir()
    abi,source=fixed_sources(model.read_bytes())
    (work/"thumb_abi.h").write_text(abi)
    (work/"escaped.c").write_text(source)
    gen.stage_library(packet/"inputs/releases/sail-0.19.tbz",work/"lib")
    for filename,pin in reset.NEW_RUNTIME.items():
        (work/filename).write_bytes(reset.checked(work/"lib"/filename,pin))
    names=["escaped.c","elf.c","rts.c","sail.c","sail_failure.c","sail_config.c","cJSON.c"]
    flags=[str(clang.resolve()),"-O0","-DHAVE_SETCONFIG","-I",str(gmp/"include")]
    subprocess.run(flags+[*names,obj,"-L",str(gmp/"lib"),"-lgmp","-lz","-o","machine"],
                   cwd=work,check=True)
    traces={}
    for key,value in inputs(packet).items():
        run=subprocess.run([work/"machine",*map(str,value["ram"])],cwd=work,
                           capture_output=True,timeout=60)
        check(not run.stderr and not run.returncode,"wrong exception exit "+key)
        traces[key]=run.stdout.decode()
    reset.write_json(work/"exits.json",traces)
    reset.write_json(work/"repaired.json",dict(model=gen.file_sha(model),object=gen.file_sha(obj),
        program=gen.file_sha(work/"machine"),header=digest(abi.encode()),driver=digest(source.encode())))


def cases_module(rows):
    lines=["import DispatchPending","import TopComposition","","namespace NiuePay.TopControl.Pending",
           "set_option autoImplicit false","set_option maxRecDepth 131072",
           "set_option maxHeartbeats 160000000","", """theorem restored (t : Bool) (a b : Nat) :
    issued patched true t a b = issued sail false t a b := by
  unfold issued
  simp only [Relation.common]""","#print axioms restored"]
    for i,(_,v) in enumerate(sorted(rows.items()),1):
        _,thumb,a,b=v["ram"]
        t="true" if thumb else "false"
        lines.append(f"""
theorem fault{i} :
    Witness {t} {a} {b} {v["word"]} {v["tag"]} "{v["location"]}" ∧
    issued patched true {t} {a} {b} = .fault 4096 {3 if thumb else 1} {v["word"]} {v["tag"]} ⟨5,0⟩ := by
  have h : Witness {t} {a} {b} {v["word"]} {v["tag"]} "{v["location"]}" :=
    ⟨by rfl',by rfl',by rfl'⟩
  exact ⟨h,(restored _ _ _).trans h.2.1⟩
#print axioms fault{i}""")
    return "\n".join([*lines,"end NiuePay.TopControl.Pending",""])


def row(line):
    return dict(zip(reset.FIELDS,map(int,line.split()),strict=True))


def compare(before,after,cases,reference):
    old=json.loads((before/"traces.json").read_bytes())
    check(old.keys()==cases.keys(),"different stopped program set")
    exits=json.loads((after/"exits.json").read_bytes()) if after else {}
    if after:
        check(exits.keys()==cases.keys(),"wrong exit set")
    for key,v in cases.items():
        item=old[key].copy()
        lines=item.pop("stdout").splitlines()
        check(item==v and len(lines)==13,"wrong reset instructions")
        thumb=v["isa"]=="T32"
        history=list(map(row,lines[:12]))
        baseline=reference["nop_w" if thumb else "arm_mov"][:12]
        check(history==baseline and history[-1]["pc"]==4096 and history[-1]["nRW"]==1 and
              history[-1]["T"]==thumb and not any(s["exception"] for s in history),
              "wrong pre-fault history")
        encounter=f'constrained 4096 {3 if thumb else 1} {v["word"]} {v["tag"]}'
        check(lines[-1]=="unmatched "+encounter,"different throw at stop")
        if after:
            target=exits[key].splitlines()
            check(len(target)==14 and lines[:12]==target[:12] and target[-1]=="escaped "+encounter,
                  "different throw after repair")
            last=row(target[-2])
            check(last["exception"]==1 and last["pc"]==4096 and last["opcode"]==v["word"] and
                  last["enc"]==(3 if thumb else 1) and last["see"]==v["tag"],"wrong fault state")
    return len(old)


PIN = "e5d44c80ef33e94c9c7ca73eb166d5ae7c173b6cf514695f829638f325570743"


def audit_run(packet,reference,model,build,before,after):
    source=read(packet/"toolchain/arm-v9.4-a/armv9.c",512<<20,audit.MODEL)
    derived=marked(source)
    cases=inputs(packet)
    old=json.loads((before/"build.json").read_bytes())
    check(old["model"]==digest(derived) and old["inputs"]==reset.NEW_RUNTIME,"changed trap")
    fixed=json.loads((after/"repaired.json").read_bytes())
    native=json.loads(build.read_bytes())
    raw=model.read_bytes()
    abi,driver=fixed_sources(raw)
    check(fixed["model"]==digest(raw)==native["inputs"]["armv9.c"] and
          fixed["object"]==native["object_sha256"] and fixed["header"]==digest(abi.encode()) and
          fixed["driver"]==digest(driver.encode()),"different fixed build")
    baseline=read(reference/"original.json",1<<20,reset.TRACE_PINS["original"])
    count=compare(before,after,cases,json.loads(baseline))
    body=cases_module(cases)
    check(body.count("#print axioms")==1+count,"wrong proof count")
    return dict(cases=count,encodings=dict(Counter(v["isa"] for v in cases.values())),
                tags=len({v["tag"] for v in cases.values()}),stopped=old,escaped=fixed,
                inputs={k:digest((HERE/k).read_bytes()) for k in
                        ["DispatchPending.lean","thumb_machine.c"]},
                proof=digest(body.encode()),original=digest(baseline),sites=audit.REPORT,
                traces=gen.file_sha(before/"traces.json"),exits=gen.file_sha(after/"exits.json")),body


def main():
    p=argparse.ArgumentParser(description=__doc__)
    for key in ("packet","reference","model","build"):
        p.add_argument("--"+key,type=Path,required=True)
    for key in ("work","gmp","clang","object"):
        p.add_argument("--"+key,type=Path)
    mode=p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--archive",type=Path)
    mode.add_argument("--out",type=Path)
    args=p.parse_args()
    if args.archive:
        target=args.archive
        report,body=audit_run(args.packet,args.reference,args.model,args.build,target,target)
        check(json.loads(read(target/"report.json",1<<20,PIN))==report and
              (target/"PendingCases.lean").read_text()==body,"wrong pending report")
        print("Matched 23 reset paths through unmatched exceptions. No program execution.")
        return
    check(args.work and args.gmp and args.clang and args.object,"supply work, GMP, Clang and Arm object")
    scratch=args.work.resolve()
    scratch.mkdir()
    before,after=scratch/"stopped",scratch/"escaped"
    collect(args.packet,before,args.gmp.resolve(),args.clang)
    repaired(args.packet,after,args.gmp.resolve(),args.clang,args.model,args.object.resolve())
    report,body=audit_run(args.packet,args.reference,args.model,args.build,before,after)
    publish(args.out,before,after,report,body)


def publish(out,before,after,report,body):
    import shutil
    out.mkdir()
    for source in [before/"traces.json",before/"build.json",after/"exits.json",after/"repaired.json"]:
        shutil.copyfile(source,out/source.name)
    (out/"PendingCases.lean").write_text(body)
    reset.write_json(out/"report.json",report)
    print(report["encodings"],report["tags"],gen.file_sha(out/"report.json"))


if __name__=="__main__":
    main()
