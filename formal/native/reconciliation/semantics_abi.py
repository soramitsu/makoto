"""Check the exception ABI, private byte writes and decoder composition."""
import argparse
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

import semantics_ir as ir
import semantics_link as link
import semantics_pending as pending
import operand_proofs as proof
from operand_proofs import check, read, serialized, HERE, digest

REPORT = "9c5b0aee1f450be5873bd48d0c5317caec5900cd8aa0945728e08d062ff90568"
IMPORTS = """import SemanticsABI
open NiuePay.SemanticsABI
def blank : NiuePay.SemanticsPending.Heap := fun _ => none
"""
FALSE = [
    'kinds[4]? = some "See"',
    'kinds[5]? = some "SError"',
    'kinds[6]? = some "Unpredictable"',
    'kinds[8]? = some "Undefined"',
    'le32 0 (install blank 0 6) = 0',
    'pending 0 (install blank 0 2) = true',
    'pending 0 (install blank 0 3) = false',
]
OUTPUT = b"tags 128\n"


def driver(model,root):
    raw = ir.restore(root/"ir/armv9.ll.gz")
    check(digest(raw)==ir.MODULES["armv9.ll"] and
          b'target triple = "arm64-apple-macosx27.2.0"' in raw and
          b'target datalayout = "e-' in raw and
          b"@have_exception = global i8 0, align 1\n" in raw and
          b"%struct.zexception = type { i32, %union.anon.39 }\n" in raw and
          b"%union.anon.39 = type { %struct.anon.42 }\n" in raw and
          b"%struct.anon.42 = type { ptr }\n" in raw,"exception layout")
    start = model.index(b"enum kind_zexception {")
    end = model.index(b"\n}",model.index(b"static void zError_Unpredictable(",start))+2
    kinds = re.findall(rb"Kind_zError_(\w+)",model[start:model.index(b"};",start)])
    theorem = read(HERE/"SemanticsABI.lean",1<<20)
    check([x.decode() for x in kinds]==json.loads(theorem.split(b"def kinds := ")[1].split(b"\n\n")[0])
          and len(kinds)==8,"enum names")
    for i,kind in enumerate(kinds):
        body = re.search(rb"^define internal void @zError_"+kind+rb"\(.*?^\}",raw,re.M|re.S)[0]
        stores = re.findall(rb"  (%\d+) = getelementptr inbounds nuw %struct.zexception, "
                            rb"ptr %\d+, i32 0, i32 0\n  store i32 (\d+), ptr \1, align 8",body)
        check(len(stores)==1 and int(stores[0][1])==i,"tag store "+kind.decode())
    template = read(HERE/"semantics_abi.c",1<<20)
    return template.replace(b"/*GENERATED*/",model[start:end])


def trial(path,gmp,files,obj,source):
    exe = ir.policy.build.link(path,gmp,source,obj,files,policy=True)
    check(subprocess.check_output([exe],cwd=path)==OUTPUT,"exception tag round trip")

def bundle(driver_bytes,logs):
    modules = {"SemanticsABI":read(HERE/"SemanticsABI.lean",1<<20).decode()}
    entries = {"SemanticsABI.lean":modules["SemanticsABI"].encode(),
               "trial.c":driver_bytes,"native.txt":OUTPUT}
    report = dict(link=link.REPORT,pending=pending.REPORT,ir=ir.REPORT,
                  modules=292,negative=FALSE,audited=proof.validate(modules,logs),
                  logs=logs,files={k:digest(v) for k,v in entries.items()})
    entries["report.json"] = serialized(report)
    return entries


def check_logs(root,all_logs):
    check(len(all_logs)==292,"missing proof module")
    for k,h in (("link",link.REPORT),("pending",pending.REPORT)):
        logs = json.loads(read(root/k/"report.json",2<<20,h))["logs"]
        check(all(all_logs[name]==v for name,v in logs.items()),"parent proof log "+k)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("semantics","integrated","packet","arm","build","gmp","lean-bin"):
        p.add_argument("--"+name,type=Path,required=name in ("semantics","integrated","packet","arm"))
    m = p.add_mutually_exclusive_group(required=True)
    m.add_argument("--out",type=Path)
    m.add_argument("--archive",type=Path)
    p.add_argument("--jobs",type=int,choices=range(1,6),default=3)
    a = p.parse_args()
    root = a.semantics
    model,files,_,_ = ir.policy.inputs(a.packet,a.arm)
    source = driver(model,root)
    read(root/"link/report.json",2<<20,link.REPORT)
    read(root/"pending/report.json",1<<20,pending.REPORT)
    if a.out:
        check(a.gmp and a.build and a.lean_bin,"need native toolchain")
        obj = ir.policy.verify_folder(a.build,model,files)
        (base,prior,pins,_),added,_,_ = link.inputs(root,a.integrated)
        old,expected,generated,_ = link.decode.inputs(a.packet,a.arm,a.integrated)
        check(pins=={k:digest(v.encode()) for k,v in old.items()} and
              all(base.get(k)==v for k,v in generated.items()),"different base proofs")
        modules = old|base|added|{k:read(HERE/(k+".lean"),1<<20).decode()
                                for k in ("SemanticsPending","SemanticsABI")}
        with TemporaryDirectory() as tmp:
            folder,lean = Path(tmp).resolve(),a.lean_bin.resolve()
            trial(folder,a.gmp,files,obj,source)
            logs = link.audit.replay(modules,folder/"proof",lean,a.jobs)
            check_logs(root,logs)
            check(all(logs[n]==v for n,v in (expected|prior).items()),"dependency changes")
            proof.reject(folder/"proof",lean,IMPORTS,FALSE)
            log = {"SemanticsABI":logs["SemanticsABI"]}
    else:
        log = json.loads(read(a.archive/"report.json",1<<20,REPORT))["logs"]
    entries = bundle(source,log)
    check(digest(entries["report.json"])==REPORT,"different tag report")
    if a.out:
        a.out.mkdir(parents=True,exist_ok=False)
        for k,v in entries.items():
            (a.out/k).write_bytes(v)
    else:
        check({q.name for q in a.archive.iterdir()}==entries.keys(),"changed tag inventory")
        for k,v in entries.items():
            check(read(a.archive/k,1<<20)==v,"different tag evidence "+k)
    print("Matched all 8 constructor tags, 128 payload transfers and the byte-level wrapper result.")


if __name__=="__main__":
    main()
