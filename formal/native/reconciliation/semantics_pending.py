"""Determine every direct write destination between a pending exception and return or catch."""
import argparse
from collections import Counter
from pathlib import Path
import re
import operand_proofs as proof
import semantics_ir as ir
import semantics_flow as control
from operand_proofs import HERE, check, read, digest

REPORT = "b030cc561466f65e5a9918da7ca979a13ae5bc3115315283d23bde1af4c67e61"
DEF = re.compile(rb"^  (%\d+) = (.+)$",re.M)
GEP = re.compile(rb"getelementptr inbounds(?: nuw)? [^,]+, ptr (%\d+)(?:, i\d+ \d+)+")
OUT = re.compile(rb"ptr dead_on_unwind noalias writable sret\((%\w+\.\w+)\) align 8 %0,")
DEST = re.compile(rb"\(ptr (?:noundef|align \d+) ([%@]\w+)")
STORE = re.compile(rb"  store [^,]+, ptr ([%@]\w+), align \d+")
CALLER = re.compile(rb" call void @(\w+)\(ptr dead_on_unwind writable sret\((%\w+\.\w+)\) align 8 (%\d+),")
COPY = b"llvm.memcpy.p0.p0.i64"
ZERO = b"llvm.memset.p0.i64"
LOCATION = b"copy_sail_string"


def classify(writer,dst,defs,output):
    if writer==LOCATION:
        check(defs.get(dst)==b"load ptr, ptr @throw_location, align 8","location escapes")
        return "diagnostic"
    if defs.get(dst,b"").startswith(b"alloca "):
        return "local"
    if output and writer==ZERO and defs.get(dst)==b"getelementptr i8, ptr %0, i64 1":
        return "result"
    member = GEP.fullmatch(defs.get(dst,b""))
    check(output and member and member[1]==b"%0" and output+b", ptr %0" in member[0] and
          writer in (b"store",ZERO),"unresolved write "+str((writer,dst,defs.get(dst))))
    return "result"


def operation(line,defs,output):
    if b" store " in line:
        m = STORE.fullmatch(line)
        check(m,"unknown store "+str(line))
        writer,dst = b"store",m[1]
    elif b" call " in line:
        writer = ir.CALL.search(line)[1]
        if writer==b"undefined_sbits":
            check(b"@undefined_sbits()" in line,"unexpected arguments")
            return "undefined","none"
        if writer.startswith(b"kill_"):
            writer = b"kill"
        check(writer in (b"kill",LOCATION,COPY,ZERO),"non-cleanup call")
        dst = DEST.search(line)[1]
        if writer==ZERO:
            check(line.endswith(b", i8 0, i64 7, i1 false)"),"different padding clear")
    else:
        check(not re.search(rb"\b(?:atomicrmw|cmpxchg|va_arg|fence|invoke|callbr|asm)\b",line),
              "unknown effect")
        return None
    return writer.decode(),classify(writer,dst,defs,output)


def suffixes(b,risk):
    """Start after the complete call or flag store. A guard takes its true edge."""
    parts = ir.LABEL.split(b)
    nodes = {-1:parts[0],**{int(k):c for k,c in zip(parts[1::2],parts[2::2])}}
    todo = []
    starts = 0
    for i,c in nodes.items():
        for m in ir.CALL.finditer(c):
            if m[1] in risk:
                todo.append((i,c.index(b"\n",m.end())))
                starts+=1
        if ir.RAISE in c:
            check(c.count(ir.RAISE)==1,"two raises")
            todo.append((i,c.index(b"\n",c.index(ir.RAISE))))
            starts+=1
    seen = {}
    while todo:
        i,offset = todo.pop()
        if (i,offset) in seen:
            continue
        tail = nodes[i][offset:]
        code,catch,_ = tail.partition(ir.CLEAR)
        seen[i,offset] = code
        if catch:
            continue
        test = ir.GUARD.search(code)
        if test:
            todo.append((int(test[3]),0))
        else:
            todo.extend((int(j),0) for j in ir.TARGET.findall(code))
    return starts,seen


def inventory(raw):
    funcs = ir.definitions(raw)
    headers = {m[1]:raw[m.start():m.start(2)] for m in ir.DEFINITION.finditer(raw)
               if b"sret(" in raw[m.start():m.start(2)]}
    risk = {k for k,b in funcs.items() if ir.RAISE in b}
    parents = {}
    for k,b in funcs.items():
        for f in set(ir.CALL.findall(b)):
            parents.setdefault(f,set()).add(k)
    risk = ir.reachable(parents,risk)-ir.HARNESS
    counts = Counter()
    outputs,details = {},{}
    for k in sorted(risk):
        b = funcs[k]
        defs = dict(DEF.findall(b))
        header = OUT.search(headers.get(k,b""))
        count,code = suffixes(b,risk)
        counts["starts"]+=count
        totals = Counter()
        for tail in code.values():
            for line in tail.splitlines():
                op = operation(line,defs,header[1] if header else None)
                if op:
                    if op[1]=="result":
                        outputs[k] = header[1]
                    name = ".".join(op)
                    counts[name]+=1
                    totals[name]+=1
        details[k.decode()] = [count,len(code),totals]
    for k,b in funcs.items():
        uses = [f for f in ir.CALL.findall(b) if f in outputs]
        if not uses:
            continue
        defs = dict(DEF.findall(b))
        matches = [m for m in CALLER.finditer(b) if m[1] in outputs]
        check(uses==[m[1] for m in matches],"unverified result pointer")
        for m in matches:
            check(outputs[m[1]]==m[2] and defs[m[3]].startswith(b"alloca "+m[2]+b","),
                  "unwind result is not a caller stack allocation")
        counts["callerBuffers"]+=len(matches)
    return dict(counts=counts,outputs=sorted(k.decode() for k in outputs),functions=len(risk)),details


IMPORTS = """import SemanticsPending
open NiuePay.SemanticsPending
def empty : Heap := fun _ => none
def lastByte : Write := ⟨⟨2^64-1,1⟩,0,[some 7]⟩"""
CONTROLS = [
    "fits ⟨⟨2^64-1,2⟩,0,[some 7]⟩ = true",
    "fits ⟨⟨0,1⟩,1,[some 7]⟩ = true",
    "fits lastByte = false",
    "perform empty lastByte 0 = some 7",
    "perform empty lastByte (2^64-1) = none",
    "perform empty ⟨⟨64,7⟩,0,List.replicate 7 (some 0)⟩ 64 = none",
]


def mutations():
    bad = [
        (b"  store i64 0, ptr @zSEE, align 8",{}),
        (b"  call void @kill_lbits(ptr noundef %4)",{b"%4":b"load ptr, ptr @current_exception, align 8"}),
        (b"  call void @copy_sail_string(ptr noundef %4, ptr noundef @.str)",
         {b"%4":b"load ptr, ptr @current_exception, align 8"}),
        (b"  call void @llvm.memset.p0.i64(ptr align 1 %1, i8 0, i64 8, i1 false)",
         {b"%1":b"getelementptr i8, ptr %0, i64 1"}),
        (b"  call void @write_mem(i64 noundef 0, i64 noundef 1)",{}),
        (b"  %3 = atomicrmw add ptr %4, i32 1 seq_cst",{}),
    ]
    for line,defs in bad:
        try:
            operation(line,defs,b"%struct.sret")
        except ValueError:
            continue
        raise ValueError("accepted changed write "+str(line))
    return [k.decode() for k,_ in bad]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for k in ("ir","flow","lean-bin"):
        p.add_argument("--"+k,type=Path,required=k!="lean-bin")
    m = p.add_mutually_exclusive_group(required=True)
    m.add_argument("--out",type=Path)
    m.add_argument("--archive",type=Path)
    a = p.parse_args()
    read(a.flow/"report.json",1<<20,control.REPORT)
    raw = ir.restore(a.ir/"armv9.ll.gz")
    check(digest(raw)==ir.MODULES["armv9.ll"] and
          b"%struct.sbits = type { i64, i64 }\n" in raw and
          b"%struct.ztuple_z8z5boolzCz0z5sbv64z9 = type { i8, %struct.sbits }\n" in raw,
          "other model or ABI")
    stats,details = inventory(raw)
    report = dict(parent=control.REPORT,ir=ir.REPORT,stats=stats,mutations=mutations())
    modules = {"SemanticsPending":read(HERE/"SemanticsPending.lean",1<<20).decode()}
    print(stats["counts"],flush=True)
    proof.seal(a,REPORT,modules,dict(writes=details),report,IMPORTS,CONTROLS)


if __name__=="__main__":
    main()
