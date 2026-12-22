"""Exercise the real A64 decoder with nonzero RAM, including paired atomic operands."""
import argparse
from collections import Counter
from itertools import product
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import closure_execution as run
from closure_execution import state,check,read,digest,serialized,policy,memory

REPORT = "8a317d898a5abe97fda78fac47930441ed44e797c4cf72766379c3bc5f121505"


def cases():
    rows = []
    for mode in [0,4]:
        for size,op,acq,rel,rt in product(range(4),range(8),range(2),range(2),[4,31]):
            code = 0x38200000 | size<<30 | acq<<23 | rel<<22 | 2<<16 | op<<12 | 1<<5 | rt
            rows.append((mode,code,1<<size,op,rt))
        for op,acq,rel in product([1,3],range(2),range(2)):
            code = 0x19200000 | acq<<23 | rel<<22 | 5<<16 | op<<12 | 1<<5 | 4
            rows.append((mode,code,16,op,4))
    check(len(set(rows))==len(rows)==528,"atomic case inventory")
    return rows


def build(driver):
    start = driver.index(b"static void invoke(")
    before = driver[:start]+b"extern unit z__DecodeA64(sail_int,uint64_t);\n"
    body = driver[start:]
    case = b"""
    if(target!=0 || args[0]<0 || args[0]>UINT32_MAX) _exit(63);
    out("__DecodeA64 2 i4096 b32:%llx ",(unsigned long long)args[0]);
    sail_int pc;
    mpz_init_set_ui(pc,4096);
    unit result=z__DecodeA64(pc,args[0]);
"""
    return before+body[:body.index(b"sail_int number[32];")]+case+body[body.index(
        b"    if(!have_exception && result!=UNIT)"):]


def corpus():
    full = [(mode,(0,code,*([0]*31)),f"__DecodeA64 2 i4096 b32:{code:x}") for mode,code,*_ in cases()]
    schedule = [(i,) for i in range(len(full))]
    image = {p:(p*139+p//257+31)%255+1 for base in [4160,0x80000040] for p in range(base,base+16)}
    return full,schedule,image


def patterns(source):
    import re
    prefix = r"^function clause __DecodeA64_LoadStore \(\(pc, \(\[([^\]]+)\] as __opcode\)\) if SEE < (\d+)\) = \{\n    SEE = (\d+);"
    slots = {}
    for fields,n,assigned in re.findall(prefix,source,re.M):
        i = int(n)
        if i not in (*range(525,549),595,668):
            continue
        check(i not in slots and n==assigned,"different load/store slot")
        mask,value = 0,0
        parts = fields.split(", ")
        check(len(parts)==32,"opcode width")
        for token in parts:
            mask = 2*mask+int(token!="_")
            value = 2*value+{"_":0,"bitone":1,"bitzero":0}[token]
        slots[i] = mask,value
    check(len(slots)==26,"atomic pattern count")
    return slots


def predicted(seeds,slots,image):
    """Third calculation. Only register seeds, opcode cases and initial RAM enter."""
    initial = {}
    for row in seeds.decode().splitlines():
        mode,*xs = row[:-2].split(" reg ")
        values = {x.split(" ",1)[0]:x.split(" ",1)[1] for x in xs}
        check(values["SEE"]=="i0","initial decode slot")
        initial[int(mode)] = {j:int(values[f"R{j}"].removeprefix("b64:"),16) for j in range(31)}
    expected,events = [],[]
    reached = Counter()
    for i,(mode,code,n,op,rt) in enumerate(cases()):
        matches = [idx for idx,(mask,bits) in slots.items() if code & mask == bits]
        check(len(matches)==1,"ambiguous opcode")
        slot, = matches
        reached[slot] += 1
        regs = initial[mode]
        addr = regs[1]
        mask = (1<<(8*n))-1
        sign = 1<<(8*n-1)
        def signed(x):
            return (x^sign)-sign
        a = sum(image[addr+j]<<(8*j) for j in range(n))
        b = (regs[4] | regs[5]<<64) if n==16 else regs[2]&mask
        result = [a+b,a&~b,a^b,a|b,max(a,b,key=signed),min(a,b,key=signed),max(a,b),min(a,b)][op]&mask
        loads = [("R",addr+j,image[addr+j]) for j in reversed(range(n))]
        stores = [("W",addr+j,(result>>(8*j))&255) for j in range(n)]
        events.append(loads+stores)
        before = f"{i} {mode} 0 __DecodeA64 2 i4096 b32:{code:x} end -1"
        if rt!=31:
            for j in range(2 if n==16 else 1):
                v = (a >> (64*j)) & ((1<<64)-1)
                if v!=regs[rt+j]:
                    before += f" reg R{rt+j} b64:{v:x}"
        expected.append(before+f" reg SEE i{slot} .\n")
    check(reached.keys()==slots.keys(),"unreached atomic slot")
    return "".join(expected).encode(),events,dict(reached)


def assemble(driver,keys,source,full,schedule,image,seeds,bank,raw_sha,log,verdicts,traffic):
    actual,ordered,changes = run.expand(seeds,bank,keys,full,schedule)
    check(actual==raw_sha,"incomplete register bank")
    slots = patterns(source)
    expected,rows,counts = predicted(seeds,slots,image)
    check(expected==bank,"independent atomic result")
    check(run.gather(log,len(full))==rows and memory.serialize(rows)==traffic,"atomic RAM mismatch")
    stats = run.coherent(rows,schedule,image)
    totals = Counter()
    for i,(expected,line) in enumerate(zip(ordered,verdicts.decode().splitlines(),strict=True)):
        k,steps,calls,reads,writes,outcome = line.split()
        check(int(k)==i and expected==outcome=="ok" and int(steps)>0,"Sail atomic "+line)
        totals.update(dict(steps=int(steps),calls=int(calls),reads=int(reads),writes=int(writes)))
    files = {"bank.txt":bank,"native.txt":log,"sail.txt":traffic,"verdicts.txt":verdicts,
             "cases.json":serialized(cases()),"image.txt":state.image_bytes(image)}
    report = dict(model=policy.MODEL,object=policy.OBJECT,driver=digest(driver),target=digest(state.plugin()),
                  execution=run.REPORT,seeds=digest(seeds),inputs=digest(state.encode(full,image,schedule)),
                  native=actual,files={k:digest(v) for k,v in files.items()},patterns=slots,counts=counts,
                  changes=changes,ram=stats,comparisons=len(full)*len(keys),interpreter=dict(totals))
    files["report.json"] = serialized(report)
    return files


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for k in ("packet","arm","effects","execution","build","gmp","switch","z3","memo"):
        p.add_argument("--"+k,type=Path,required=k in ("packet","arm","effects","execution"))
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--archive",type=Path)
    mode.add_argument("--out",type=Path)
    a = p.parse_args()
    model,runtime,direct,keys,_,_ = state.generate(a)
    driver = build(direct)
    source = policy.source(a.packet)[1]
    full,schedule,image = corpus()
    base = json.loads(read(a.execution/"report.json",1<<20,run.REPORT))
    original = read(a.execution/"seeds.txt",1<<20,base["files"]["seeds.txt"])
    if a.out:
        check(all((a.build,a.gmp,a.switch,a.z3)),"supply --build --gmp --switch and --z3")
        with TemporaryDirectory() as tmp:
            work = Path(tmp).resolve()
            plain,log = state.native(work,a,model,runtime,driver,state.encode(full,image,schedule))
            raw_sha = digest(plain)
            seeds,bank = state.reduce_bank(plain,keys,full,schedule)
            check(seeds==original,"initial register mismatch")
            verdicts,traffic = run.sail_run(a,work,seeds,bank,state.image_bytes(image))
    else:
        info = json.loads(read(a.archive/"report.json",1<<20,REPORT))
        raw_sha = info["native"]
        def pinned(k):
            return read(a.archive/k,2<<20,info["files"][k])
        bank,log,verdicts,traffic = map(pinned,("bank.txt","native.txt","verdicts.txt","sail.txt"))
    result = assemble(driver,keys,source,full,schedule,image,original,bank,raw_sha,log,verdicts,traffic)
    measured = digest(result["report.json"])
    print("528 atomic decode and execution cases",measured,flush=True)
    check(measured==REPORT,"different atomic report")
    if a.out:
        a.out.mkdir(parents=True,exist_ok=False)
        for k,v in result.items():
            (a.out/k).write_bytes(v)
    else:
        check(set(p.name for p in a.archive.iterdir())==result.keys(),"archive inventory")
        for k,v in result.items():
            check(read(a.archive/k,2<<20)==v,"changed "+k)


if __name__=="__main__":
    main()
