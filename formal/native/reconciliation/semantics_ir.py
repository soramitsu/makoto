"""Extract scratch lifetimes and exceptional control flow from the qualified ARM object inputs."""
import argparse
from collections import Counter, defaultdict
import gzip
import json
from pathlib import Path
import re
import struct
import subprocess
from tempfile import TemporaryDirectory
import zlib

from integrated_build import Policy as policy
import operand_proofs as proof
from operand_proofs import read, check, digest, serialized

MODULES = {
    "armv9.ll":"8d91f21c8503f47c95eb1362e513fc6ac81464ada3f5f2ee127107d496e8ef9d",
    "cJSON.c.ll":"eeb9ec750c3bb35b526d2342062a66eb161260c7149daca4c11e2edb048ad716",
    "elf.c.ll":"cf014076c8b184f0a5ed9a201e1357643cacd2eedb2909932f5add2565c34daf",
    "rts.c.ll":"c86595f6137124cf887496ef7ab4103f9336797d96f67967c30358792ff132d8",
    "sail.c.ll":"92ccf522b662353e4a76f6dd53cddb674454dc2c145aae916bafb2173ca19a81",
    "sail_config.c.ll":"40a91ab8a460ecde2c10f7522c801346ca62d1336e0f82c7865aedce132d8b9f",
    "sail_failure.c.ll":"8ee184d2d2c54af090e5e169541e734c1f63b08024a6b5734e454256953a7024",
}
ROOTS = {b"z__DecodeA64",b"z__DecodeA32",b"z__DecodeT16",b"z__DecodeT32"}
HARNESS = {b"model_test",b"model_main",b"armv9main",b"model_init",b"model_fini"}
CLEAN = {b"copy_sail_string",b"undefined_sbits",b"llvm.memcpy.p0.p0.i64",b"llvm.memset.p0.i64"}
DEFINITION = re.compile(rb"^define [^\n]+?@([\w.]+)\([^\n]+\{\n(.*?)^\}",re.M|re.S)
CALL = re.compile(rb" call [^\n@]+?@([\w.]+)\(")
GUARD = re.compile(rb"  (%\d+) = load i8, ptr @have_exception, align 1\n"
                   rb"  (%\d+) = trunc i8 \1 to i1\n  br i1 \2, label %(\d+), label %(\d+)")
LABEL = re.compile(rb"^(\d+):[^\n]*$",re.M)
TARGET = re.compile(rb"label %(\d+)")
TERM = re.compile(rb"^  (br|ret|switch|unreachable)\b",re.M)
REF = re.compile(rb"@([\w.]+)(?![\w.(])")
CELL = re.compile(rb"@zghz3(\d+)")
RESET = re.compile(rb"  call void @recreate_(\w+)\(ptr noundef @zghz3(\d+)\)")
RAISE = b"  store i8 1, ptr @have_exception, align 1"
CLEAR = b"  store i8 0, ptr @have_exception, align 1"
WORK, THROW, CATCH, INVOKE, USE, INIT = 0,1,2,4,65536,131072
RETURN, TRAP, TEST, JUMP = range(4)


def compile_ir(a,model,files,folder):
    obj = policy.verify_folder(a.build,model,files)
    rt = folder/"rt"
    rt.mkdir()
    (folder/"armv9.c").write_bytes(model)
    flags = ["-I",str(a.gmp.resolve()/"include"),"-O0","-DHAVE_SETCONFIG","-w"]
    def run(cwd,*args):
        subprocess.run(["/usr/bin/clang",*args],check=True,cwd=cwd)
    for f,b in files.items():
        (rt/f).write_bytes(b)
        if f.endswith(".h"):
            (folder/f).write_bytes(b)
    run(folder,*flags,"-Dmain=armv9main","-c","-emit-llvm","armv9.c","-o","armv9.bc")
    run(folder,"-S","-emit-llvm","-O0","armv9.bc","-o","armv9.ll")
    run(folder,"-O0","-c","armv9.ll","-o","roundtrip.o")
    check(read(folder/"roundtrip.o",128<<20)==obj,"different machine code")
    for f in files:
        if f.endswith(".c"):
            run(rt,*flags,"-S","-emit-llvm",f,"-o",f+".ll")


def definitions(raw):
    funcs = dict(DEFINITION.findall(raw))
    check(len(funcs)==raw.count(b"\ndefine "),"missed definition")
    return funcs


def reachable(graph,entries):
    seen, todo = set(entries),list(entries)
    while todo:
        for f in graph.get(todo.pop(),()):
            if f not in seen:
                seen.add(f)
                todo.append(f)
    return seen


def lifecycle(funcs):
    phases = []
    for prefix,op,root in [(b"startup_",b"create",b"model_init"),(b"finish_",b"kill",b"model_fini")]:
        phase = {}
        pattern = re.compile(rb"  call void @"+op+rb"_(\w+)\(ptr noundef @zghz3(\d+)\)\n")
        for f,body in funcs.items():
            if f.startswith(prefix):
                check(pattern.sub(b"",body)==b"  ret void\n","nonlinear lifetime "+str(f))
                phase[f[len(prefix):]] = pattern.findall(body)
        calls = CALL.findall(funcs[root].split(b"  br ",1)[0])
        check(Counter(f for f in calls if f.startswith(prefix))==
              Counter(prefix+f for f in phase),"lifetime not unconditional")
        phases.append(phase)
    start,finish = phases
    check(start.keys()==finish.keys(),"unpaired startup")
    owners,types = {},Counter()
    for f,rows in start.items():
        check(f in funcs and rows==finish[f][::-1],"teardown order "+str(f))
        for ty,c in rows:
            check(c not in owners,"two owners")
            types[ty.decode()]+=1
            owners[c] = f
    for f,b in funcs.items():
        if not f.startswith((b"startup_",b"finish_")):
            check(Counter(RESET.findall(b))==Counter(start.get(f,())) and
                  all(owners.get(c)==f for c in CELL.findall(b)),"reset or owner "+str(f))
    return start,types


def runtime(mods,external,decoders):
    rt = {}
    for name,raw in mods.items():
        if name=="armv9.ll":
            continue
        check(b"@zghz3" not in raw and b"@have_exception" not in raw,"direct runtime access")
        for k,v in definitions(raw).items():
            # Static functions in different translation units share a conservative summary.
            rt.setdefault(k,[]).append(v.replace(b'@"\\01_fputs"',b"@_fputs"))
    graph = {k:set(CALL.findall(b"\n".join(v))) for k,v in rt.items()}
    live = reachable(graph,external & decoders)
    indirect = []
    for k in live & rt.keys():
        for b in rt[k]:
            if len(CALL.findall(b))!=b.count(b" call "):
                indirect.append(k.decode())
    leaves = sorted(k.decode() for k in live-rt.keys())
    return dict(reachable=len(live & rt.keys()),leaves=leaves,indirect=sorted(indirect))


def summaries(funcs,owned):
    bodies = {k:b for k,b in funcs.items() if k not in HARNESS and not k.startswith((b"startup_",b"finish_"))}
    graph = {k:set(CALL.findall(b)) for k,b in bodies.items()}
    external = set().union(*graph.values())-bodies.keys()
    check(not external.intersection(funcs),"unexpected harness call")
    cleanup = reachable(graph,CLEAN | {k for k in external|bodies.keys() if k.startswith(b"kill_")})
    decoders = reachable(graph,ROOTS)
    reverse = defaultdict(set)
    for f,ks in graph.items():
        for k in ks:
            reverse[k].add(f)
    risk = reachable(reverse,{f for f,b in bodies.items() if RAISE in b})
    check(not risk.intersection(cleanup) and not any(CLEAR in bodies[k] for k in decoders & bodies.keys()),
          "nontransparent cleanup or decoder catch")
    ranks = {k:0 for k in external}
    def depth(f):
        if f not in ranks:
            ranks[f] = 1+max((depth(k) for k in graph[f] if k!=f),default=0)
        return ranks[f]
    names = sorted(bodies.keys()|external)
    check(len(names)+INVOKE<USE,"symbol overflow")
    rows = []
    for f in names:
        size = len(owned.get(f,()))
        check(size<USE and not (size and f in graph.get(f,())),"recursive scratch")
        rows.append([depth(f),size,int(f in risk),int(f in cleanup),int(f in decoders)])
    return bodies,names,rows,external,decoders


def block(raw,ids,indices,symbols,stats):
    terms = TERM.findall(raw)
    check(len(terms)==1,"block terminator "+str(terms))
    edges = [ids[int(k)] for k in TARGET.findall(raw)]
    g = GUARD.search(raw)
    if edges:
        check(terms[0] in (b"br",b"switch"),"non-branch edge")
        kind = TEST if g else JUMP
        if g:
            check(edges==[ids[int(g[3])],ids[int(g[4])]] and
                  not raw[g.end():].strip(),"flag transfer")
    else:
        check(terms[0] in (b"ret",b"unreachable"),"missing target")
        kind = RETURN if terms[0]==b"ret" else TRAP
    actions = []
    for line in raw.splitlines():
        if b"@" not in line:
            continue
        if b"@have_exception" in line:
            if line==RAISE:
                actions.append(THROW)
            elif line==CLEAR:
                actions.append(CATCH)
            else:
                check(g and line==g[0].splitlines()[0],"unknown flag use")
            continue
        if b"@recreate_" in line:
            m = RESET.fullmatch(line)
            if m:
                actions.extend([INVOKE+symbols[b"recreate_"+m[1]],INIT+indices[m[2]]])
                continue
        # All argument evaluations precede the call, including every direct scratch operand.
        for k in REF.findall(line):
            if k.startswith(b"zghz3"):
                actions.append(USE+indices[k[5:]])
            elif not k.startswith((b".str",b"__const.")) and k!=b"throw_location":
                actions.append(WORK)
        if b" call " in line:
            actions.append(INVOKE+symbols[CALL.search(line)[1]])
    stats["edges"]+=len(edges)
    stats["guards"]+=int(kind==TEST)
    stats["events"]+=len(actions)
    return actions,kind,edges


def certificate(f,b,indices,symbols,rows,stats):
    pieces = LABEL.split(b)
    ids = {int(k):i+1 for i,k in enumerate(pieces[1::2])}
    blocks = [block(c,ids,indices,symbols,stats) for c in pieces[::2]]
    who = rows[symbols[f]]
    n = len(blocks)
    stats["blocks"]+=n
    check(n==len(ids)+1,"duplicate block")
    need,gen,pending,parents = [0]*n,[0]*n,[0]*n,[[] for _ in blocks]
    on = set()
    for i,(acts,kind,edges) in enumerate(blocks):
        for j in edges:
            parents[j].append(i)
        may = False
        for a in acts:
            if a>=INIT:
                gen[i] |= 1<<(a-INIT)
                stats["resets"]+=1
            elif a>=USE:
                need[i] |= (1<<(a-USE)) & ~gen[i]
                stats["operands"]+=1
            elif a==THROW or (a>=INVOKE and rows[a-INVOKE][2]):
                may = True
                stats["raises" if a==THROW else "callsMayThrow"]+=1
                check(a==THROW or kind==TEST,"unchecked call")
            elif a==CATCH:
                may = False
                stats["catches"]+=1
        if may or who[3]:
            on.add(i)
    # Least incoming demand for every direct reference, including loop back edges.
    todo = list(range(n))
    while todo:
        j = todo.pop()
        for i in parents[j]:
            new = need[i] | (need[j] & ~gen[i])
            if new!=need[i]:
                need[i] = new
                todo.append(i)
    check(not need[0],"use before reset "+str(f)+" "+str(need[0]))
    def exceptional(i):
        acts,kind,edges = blocks[i]
        if CATCH in acts:
            return []
        check(kind!=TRAP,"pending trap "+str(f))
        return edges[:1] if kind==TEST else edges
    def mark(i):
        if not pending[i]:
            pending[i] = 1 if who[3] else -1
            if not who[3]:
                pending[i] = 1+max((mark(j) for j in exceptional(i)),default=0)
        check(pending[i]>0,"pending cycle "+str(f))
        return pending[i]
    for i in on:
        for j in exceptional(i):
            mark(j)
    if who[3]:
        mark(0)
    result = bytearray(struct.pack("<I",n))
    for i,(acts,kind,edges) in enumerate(blocks):
        may = bool(pending[i])
        for a in acts:
            if a==CATCH:
                may = False
            elif may:
                check(INVOKE<=a<USE and rows[a-INVOKE][3],
                      "pending effect "+str((f,i,a,acts[:8])))
                stats["cleanupCalls"]+=1
            elif a==THROW or (INVOKE<=a<USE and rows[a-INVOKE][2]):
                may = True
        if pending[i]:
            stats["pendingBlocks"]+=1
        width = (need[i].bit_length()+7)//8
        result.extend(struct.pack("<IBIII",pending[i],kind,width,len(edges),len(acts)))
        result.extend(need[i].to_bytes(width,"big"))
        result.extend(struct.pack("<%dI"%(len(edges)+len(acts)),*edges,*acts))
    stats["maxUnwind"] = max(stats["maxUnwind"],max(pending))
    return result


def extract(mods):
    funcs = definitions(mods["armv9.ll"])
    owned,types = lifecycle(funcs)
    bodies,names,rows,external,decoders = summaries(funcs,owned)
    graph = runtime(mods,external,decoders)
    symbols = {k:i for i,k in enumerate(names)}
    data = bytearray(struct.pack("<I",len(names)))
    for row in rows:
        data.extend(struct.pack("<IIBBB",*row))
    stats = Counter()
    for k in names:
        if k in bodies:
            b = bodies[k]
            check(b.count(b" call ")==len(CALL.findall(b)) and
                  not any(s in b for s in [b"invoke ",b"callbr ",b"indirectbr "]),"indirect call "+str(k))
            indices = {c:i for i,(_,c) in enumerate(owned.get(k,()))}
            data.extend(certificate(k,b,indices,symbols,rows,stats))
            stats["calls"]+=b.count(b" call ")
        else:
            data.extend(bytes(4))
    check(stats["resets"]==sum(types.values()),"incomplete reset projection")
    stats.update(dict(definitions=len(funcs),functions=len(bodies),external=len(external),
                      decoders=len(decoders),startupPairs=len(owned),
                      owners=sum(bool(v) for v in owned.values()),
                      maxCells=max(map(len,owned.values())),rank=max(s[0] for s in rows),
                      throws=sum(s[2] for s in rows),cleanup=sum(s[3] for s in rows)))
    return data,dict(stats=stats,runtime=graph,cells=types,
                     symbols=digest(b"\n".join(names)),flow=digest(data))


FLOW = "290bacba347746614ff9e3b946224f85c7ccdee399edc97ae091ba2c2d180901"
REPORT = "4b5045d67e55c4c1ed740062378bbd43329da82c3088bd4238f1fbf0a041e86a"


def restore(p):
    inflater = zlib.decompressobj(31)
    raw = inflater.decompress(read(p,96<<20),350<<20)
    check(inflater.eof and not inflater.unused_data and not inflater.unconsumed_tail,"invalid IR gzip")
    return raw


def obtain(a,folder):
    model,files,_,_ = policy.inputs(a.packet,a.arm)
    if a.out:
        check(a.build and a.gmp,"need --build and --gmp")
        compile_ir(a,model,files,folder)
    mods = {}
    for k,h in MODULES.items():
        path = (folder if k=="armv9.ll" else folder/"rt")/k
        mods[k] = restore(a.archive/(k+".gz")) if a.archive else read(path,350<<20)
        check(digest(mods[k])==h,"different intermediate code "+k)
    return mods


PENDING_REPORT = "b030cc561466f65e5a9918da7ca979a13ae5bc3115315283d23bde1af4c67e61"
ABI_REPORT = "9c5b0aee1f450be5873bd48d0c5317caec5900cd8aa0945728e08d062ff90568"
FLOW_REPORT = "ddcfb3743a13fc3447a3a067c015b8f0730b772e2e11328091b024fc236ca342"
ABI_OUTPUT = b"tags 128\n"
PLAN = proof.HERE/"semantics_records/cases.json"


def record(mode,*inputs,args=()):
    return proof.run_checker("reconciliation/semantics_records",[mode,*args],
                             [v if isinstance(v,bytes) else serialized(v) for v in inputs])


def abi_driver(model,root):
    raw = restore(root/"ir/armv9.ll.gz")
    check(digest(raw)==MODULES["armv9.ll"],"different LLVM module")
    return record("driver",model,raw,read(proof.HERE/"SemanticsABI.lean",1<<20),
                  read(proof.HERE/"semantics_abi.c",1<<20))


def run_abi(a):
    import semantics_link as link
    model,files,_,_ = policy.inputs(a.packet,a.arm)
    source = abi_driver(model,a.semantics)
    parents = link.component_logs(a.semantics)
    module = read(proof.HERE/"SemanticsABI.lean",1<<20)
    if a.out:
        check(a.gmp and a.build and a.lean_bin,"need native toolchain")
        obj = policy.verify_folder(a.build,model,files)
        modules,parents = link.closure(a,parents)
        controls = json.loads(record("plan",args=(PLAN,)))["abi"]
        with TemporaryDirectory() as tmp:
            folder,lean = Path(tmp).resolve(),a.lean_bin.resolve()
            exe = policy.build.link(folder,a.gmp,source,obj,files,policy=True)
            check(subprocess.check_output([exe],cwd=folder)==ABI_OUTPUT,"exception tag round trip")
            logs = link.audit.replay(modules,folder/"proof",lean,a.jobs)
            log = json.loads(record("abi-logs",logs,parents))
            proof.reject(folder/"proof",lean,controls["imports"],controls["controls"])
    else:
        log = json.loads(read(a.archive/"report.json",1<<20,ABI_REPORT))["logs"]
    meta = dict(link=link.REPORT,pending=PENDING_REPORT,ir=REPORT,logs=log,
                audited=proof.validate({"SemanticsABI":module.decode()},log))
    report = record("abi",meta,module,source,args=(PLAN,))
    proof.publish(a,ABI_REPORT,{"SemanticsABI.lean":module,"trial.c":source,
                                "native.txt":ABI_OUTPUT,"report.json":report})
    print("Matched all 8 constructor tags, 128 payload transfers and the byte-level wrapper result.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--abi",action="store_true")
    parser.add_argument("--jobs",type=int,choices=range(1,6),default=3)
    for key in ("packet","arm","build","gmp","lean-bin","semantics","integrated"):
        parser.add_argument("--"+key,type=Path,required=key in ("arm","packet"))
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out",type=Path)
    mode.add_argument("--archive",type=Path)
    a = parser.parse_args()
    if a.abi:
        if not (a.semantics and a.integrated):
            parser.error("--abi requires --semantics and --integrated")
        return run_abi(a)
    if a.semantics or a.integrated or a.lean_bin:
        parser.error("use --semantics, --integrated and --lean-bin with --abi")
    with TemporaryDirectory() as tmp:
        modules = obtain(a,Path(tmp))
    data,report = extract(modules)
    check(digest(data)==FLOW and not report["runtime"]["indirect"],"changed control flow")
    report.update(model=policy.MODEL,object=policy.OBJECT,runtimeSources=policy.build.RUNTIME,
                  modules=MODULES,roots=sorted(k.decode() for k in ROOTS))
    blob = serialized(report)
    print("Control flow",digest(blob),report["stats"],flush=True)
    check(digest(blob)==REPORT,"different report")
    if a.archive:
        check(read(a.archive/"report.json",1<<20)==blob and read(a.archive/"flow.bin",32<<20)==data and
              {p.name for p in a.archive.iterdir()}=={"flow.bin","report.json"}|
              {k+".gz" for k in modules},"flow inventory")
    else:
        a.out.mkdir(parents=True,exist_ok=False)
        (a.out/"flow.bin").write_bytes(data)
        (a.out/"report.json").write_bytes(blob)
        for k,v in modules.items():
            (a.out/(k+".gz")).write_bytes(gzip.compress(v,compresslevel=4,mtime=0))


if __name__=="__main__":
    main()
