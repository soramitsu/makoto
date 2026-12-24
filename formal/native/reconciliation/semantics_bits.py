"""Check LP64 bit primitive calls, result pointer forwarding and the optional single-bit repair."""
import argparse
from collections import Counter
import difflib
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

import operand_proofs as proof
import semantics_ir as ir
import semantics_flow as control
from operand_proofs import HERE, read, digest, check

MODULES = ["SemanticsFlow","SemanticsPointers","IntegratedShift","IntegratedShiftCall",
           "SemanticsBits","SemanticsFixed"]
REPORT = "6a19064f0145e9b41fa9fba5a823cdad10d49b77eebe92673210d04feaa8ed10"
ALLOC = re.compile(rb"  call void @create_lbits\(ptr noundef (@zghz3\d+)\)")
LOCAL = re.compile(rb"@zghz3\d+")
FIRST = re.compile(rb"  call void @(\w+)\(ptr noundef (@zghz3\d+)[,)]")
READ = re.compile(rb"  (%\d+) = load \[2 x i64\], ptr ([%@]\w+), align 8")
INDEX = re.compile(rb"  store i64 0, ptr (%\d+), align 8\n"
                   rb"  (%\d+) = load i64, ptr \1, align 8\n"
                   rb"(?:  (%\d+) = load i64, ptr ([@%]\w+), align 8\n)?"
                   rb"  %\d+ = call i64 @update_fbits\(i64 noundef \2, i64 noundef 0, i64 noundef (%\d+|[01])\)")
PRIMITIVE = re.compile(rb"  call void @(append|append_64|arith_shiftr|set_slice|update_lbits)\(ptr noundef ([%@]\w+), (.*)\)")
OLD = b"""fbits update_fbits(const fbits op, const uint64_t n, const fbits bit)
{
     if ((bit & 1) == 1) {
          return op | (bit << n);
     } else {
          return op & ~(bit << n);
     }
}"""
NEW = OLD.split(b"{")[0]+b"""{
     const fbits mask = UINT64_C(1) << n;
     return (bit & 1) == 1 ? op | mask : op & ~mask;
}"""


def uses(b,token):
    return re.findall(rb"^.*"+token+rb"\b.*$",b,re.M)


def forwarding(funcs,first):
    """Follow the address of the result descriptor, including temporary pointer spills."""
    visited,todo = set(),list(first)
    forwarded = Counter()
    fields = Counter()
    while todo:
        f = todo.pop()
        if f in visited:
            continue
        visited.add(f)
        b = funcs[f]
        initial, = uses(b,b"%0")
        slot = re.fullmatch(rb"  store ptr %0, ptr (%\d+), align 8",initial)[1]
        spill = uses(b,slot)
        check(spill[:2]==[b"  "+slot+b" = alloca ptr, align 8",initial],"output spill "+str(f))
        for fetch in spill[2:]:
            out = re.fullmatch(rb"  (%\d+) = load ptr, ptr "+slot+rb", align 8",fetch)[1]
            for line in uses(b,out):
                if line==fetch:
                    continue
                refs = re.findall(out+rb"\b",line)
                check(len(refs)==1,"repeated pointer")
                call = re.match(rb"  call void @(\w+)\(ptr noundef "+out+rb"[,\)]",line)
                if call:
                    todo.append(call[1])
                    forwarded[call[1].decode()]+=1
                    continue
                access = re.fullmatch(rb"  (%\d+) = getelementptr inbounds nuw %struct.lbits, ptr "+
                                      out+rb", i32 0, i32 ([01])",line)
                check(access is not None,"unclassified output address "+str(line))
                ptr = access[1]
                for op in uses(b,ptr):
                    if op==line:
                        continue
                    if access[2]==b"1":
                        check(re.fullmatch(rb"  %\d+ = load ptr, ptr "+ptr+rb", align 8",op),
                              "payload rebinding "+str(op))
                        fields["payloadReads"]+=1
                    else:
                        check(re.fullmatch(rb"  (?:%\d+ = load i64|store i64 [%\d]+), ptr "+
                                           ptr+rb", align 8",op),"length use "+str(op))
                        fields["length"]+=1
    return dict(closure=sorted(f.decode() for f in visited),calls=forwarded,fields=fields)


def pointers(funcs,roots):
    first = Counter()
    loads = 0
    for name,b in funcs.items():
        if name.startswith((b"startup_",b"finish_")):
            continue
        for line in re.findall(rb"^.*@zghz3.*$",b,re.M):
            cells = [c for c in LOCAL.findall(line) if c in roots]
            if not cells:
                continue
            readOp = READ.fullmatch(line)
            if readOp and cells==[readOp[2]]:
                loads+=1
                continue
            call = FIRST.match(line)
            check(call and cells==[call[2]],"escaping scratch address "+str(line))
            first[call[1]]+=1
    return first,loads


def sites(funcs,roots):
    counts = Counter()
    sites = []
    for name,b in funcs.items():
        if b"@update_fbits(" in b:
            found = list(INDEX.finditer(b))
            check(len(found)==b.count(b"@update_fbits("),"initial value or index "+str(name))
            for m in found:
                check(m[3]==m[5] or m[5] in (b"0",b"1"),"bad update argument")
                counts["update_fbits"]+=1
                sites.append([name.decode(),m.start(),"update_fbits",m[5].decode()])
        for m in PRIMITIVE.finditer(b):
            op,dst,args = m[1].decode(),m[2],m[3]
            counts[op]+=1
            # No intervening writes between loading either operand and calling.
            before = b[max(0,m.start()-512):m.start()].splitlines()
            loads = {}
            for line in reversed(before):
                readOp = READ.fullmatch(line)
                if readOp:
                    loads[readOp[1]] = readOp[2]
                elif not re.fullmatch(rb"  %\d+ = load (?:ptr|i64), ptr [%@]\w+, align 8",line):
                    break
            src = [loads[v] for v in re.findall(rb"\[2 x i64\] (%\d+)",args)]
            check(len(src)==(2 if op in ("append","set_slice") else 1),"wrong arity")
            if dst not in roots:
                check(op=="append" and re.search(rb"  "+dst+rb" = load ptr, ptr %4, align 8",b)
                      and b"  store ptr %0, ptr %4, align 8" in b,"nonlocal output")
                counts["callerOutput"]+=1
            if not set(src)<=roots:
                check(op=="arith_shiftr" and name==b"zASR_C" and src==[b"%4"] and
                      b"  store [2 x i64] %1, ptr %4, align 8" in b,"nonlocal input")
                counts["callerInput"]+=1
            if dst==src[0]:
                counts[op+"InPlace"]+=1
            if op in ("append","set_slice","arith_shiftr"):
                check(dst!=src[-1],"destructive alias")
            if op=="append_64":
                check(dst==src[0],"chunk width not inherited")
            sites.append([name.decode(),m.start(),op,dst.decode(),*[v.decode() for v in src]])
    for op in ("append","append_64","arith_shiftr","set_slice","update_lbits","update_fbits"):
        check(counts[op] and counts[op]==sum(b.count(b"@"+op.encode()+b"(") for b in funcs.values()),
              "incomplete "+op)
    return counts,sites


def inspect(folder):
    read(folder/"report.json",1<<20,ir.REPORT)
    modules = {}
    for k,h in ir.MODULES.items():
        raw = ir.restore(folder/(k+".gz"))
        check(digest(raw)==h,"wrong IR "+k)
        modules[k] = ir.definitions(raw)
    funcs = modules.pop("armv9.ll")
    roots = {c for b in funcs.values() for c in ALLOC.findall(b)}
    first,loads = pointers(funcs,roots)
    index = dict(funcs)
    duplicates = set()
    for m in modules.values():
        duplicates.update(index.keys() & m.keys())
        index.update(m)
    graph = forwarding(index,first)
    check(not {n.encode() for n in graph["closure"]} & duplicates,"ambiguous definition")
    counts,table = sites(funcs,roots)
    return dict(calls={k.decode():n for k,n in first.items()},loads=loads,scratch=len(roots),
                forwarding=graph,uses=counts),table


IMPORTS = """import SemanticsBits
import SemanticsFixed
open NiuePay.SemanticsBits NiuePay.SemanticsFixed NiuePay.IntegratedShiftCall
def m : Memory := fun p => if p = 0 then 2 else 3
def x : Bank := fun p i => decide (p = 0 ∧ i = 0)
"""
CONTROLS = [
    "original 1 0 0 = 0",
    "repaired 1 0 0 = 1",
    "repaired 0 63 1 = 0",
    "repaired 0 0 2 = 2",
    "original 0 0 3 = 1",
    "concat m 1 0 1 2 1 = 11",
    "concat m 2 0 1 2 2 = 8",
    "shiftInto m 0 0 2 1 0 = 3",
    "shiftInto m 1 0 2 1 1 = 1",
    "loop 0 1 0 2 x 0 2 = false",
    "loop 1 1 0 2 x 1 1 = false",
    "loop 1 1 0 2 x 0 0 = false",
]
OUTPUT = [b"fixed 512 128 1\nlong 37632\n",b"fixed 512 0 0\nlong 37632\n"]


def repair(source):
    check(source.count(OLD)==1,"single bit primitive changed")
    candidate = source.replace(OLD,NEW)
    patch = "".join(difflib.unified_diff(source.decode().splitlines(True),
        candidate.decode().splitlines(True),fromfile="a/lib/sail.c",tofile="b/lib/sail.c")).encode()
    return candidate,patch


def native(folder,gmp,driver,files,obj,candidate):
    build = ir.policy.build
    # The first link enforces all previous pins, including both integrated runtime repairs.
    exe = build.link(folder,gmp,driver,obj,files,policy=True)
    check(subprocess.check_output([exe],cwd=folder)==OUTPUT[0],"original runtime behavior")
    (folder/"sail.c").write_bytes(candidate)
    subprocess.run(["/usr/bin/clang","-Wl,-reproducible","-O0","-DHAVE_SETCONFIG",
                    "-I",gmp.resolve()/"include","trial.c",*build.SOURCES,"armv9.o",
                    "-L",gmp.resolve()/"lib","-lgmp","-lz","-o","candidate"],cwd=folder,check=True)
    check(subprocess.check_output([folder/"candidate"],cwd=folder)==OUTPUT[1],"repaired runtime behavior")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for key in ("packet","arm","ir","flow","build","gmp","lean-bin"):
        p.add_argument("--"+key,type=Path,required=key in ("packet","arm","ir","flow"))
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out",type=Path)
    mode.add_argument("--archive",type=Path)
    a = p.parse_args()
    read(a.flow/"report.json",1<<20,control.REPORT)
    model,files,_,_ = ir.policy.inputs(a.packet,a.arm)
    stats,table = inspect(a.ir)
    changed,patch = repair(files["sail.c"])
    driver = read(HERE/"semantics_bits.c",1<<20)
    if a.out:
        check(a.build and a.gmp and a.lean_bin,"need --build, --gmp and --lean-bin")
        obj = ir.policy.verify_folder(a.build,model,files)
        with TemporaryDirectory() as tmp:
            native(Path(tmp).resolve(),a.gmp,driver,files,obj,changed)
    print(len(table),"bit primitive calls",len(stats["forwarding"]["closure"]),"result handlers",flush=True)
    modules = {k:read(HERE/(k+".lean"),1<<20).decode() for k in MODULES}
    report = dict(parent=control.REPORT,ir=ir.REPORT,model=ir.policy.MODEL,object=ir.policy.OBJECT,
                  before=digest(files["sail.c"]),after=digest(changed))
    proof.seal(a,REPORT,modules,{"sites":table,"pointers":stats},report,IMPORTS,CONTROLS,
               {"update.patch":patch,"trial.c":driver,"original.txt":OUTPUT[0],"candidate.txt":OUTPUT[1]})


if __name__=="__main__":
    main()
