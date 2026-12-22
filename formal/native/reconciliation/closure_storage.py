"""Check sparse RAM and tag storage, and replay the full state comparison log in Lean."""
import argparse
import json
import os
from pathlib import Path
import re
import struct
import subprocess
from tempfile import TemporaryDirectory

import closure_execution as execution
import operand_proofs as proof
from closure_state import check,read,digest,policy,memory,events,HERE

REPORT = "547fc58525be3297edddd2c72e97a687e0b1aee6ca2170fa64eb05dbb923d0a3"
MODULES = ["ConcreteRam","ConcreteRamRead","ConcreteRamWrite","ConcreteRamBlocks",
           "ClosureStorage","ClosureEffects"]
IMPORTS = """import ClosureEffects
open NiuePay.ClosureStorage NiuePay.ConcreteRam"""
CONTROLS = [
    "base 0xffffff = base 0x1000000",
    "offset 0x1000000 = 1",
    "offset 0xffffffffffffffff = 0",
    "load false 0 (store false 0 true []) = false",
    "load false 0 (store false 0x1000000 true []) = true",
    "load false 0 (store false 0 false (store false 0 true [])) = true",
    "(store false 5 true (store false 0 false [])).length = 2",
    "(store false 0x1000000 false (store false 0 false [])).length = 1",
    "(run [] [.read 0 1]).isSome = true",
    "(run [] [.write 0 1, .read 0 1]).isSome = false",
    "(run [] [.write 0 1, .read 0x1000000 1]).isSome = true",
    "(run [] [.write 0 1, .write 0 2, .read 0 1]).isSome = true",
]


def layout(raw):
    source = re.sub(r"/\*.*?\*/|//[^\n]*"," ",raw.decode(),flags=re.S)
    source = " ".join(source.split())
    def unique(fragment):
        check(source.count(" ".join(fragment.split()))==1,"storage mismatch")
    unique("uint64_t MASK = 0xFFFFFFul;")
    for tag in (False,True):
        node,ty,head = ("tag_block","bool","sail_tags") if tag else ("block","uint8_t","sail_memory")
        fetch = "bool read_tag_bool(const uint64_t address)" if tag else "uint64_t read_mem(uint64_t address)"
        update = ("unit write_tag_bool(const uint64_t address, const bool tag)" if tag else
                  "void write_mem(uint64_t address, uint64_t byte)")
        zero,cast,assign,early,end = (("false","","tag","return UNIT;","return UNIT;") if tag else
                                     ("0x00","(uint64_t)","(uint8_t) byte","return;",""))
        unique(f"struct {node} {{ uint64_t block_id; {ty} *mem; struct {node} *next; }}; "
               f"struct {node} *{head} = NULL;")
        start = f"""{{
            uint64_t mask = address & ~MASK;
            uint64_t offset = address & MASK;
            struct {node} *current = {head};
            while (current != NULL) {{
              if (current->block_id == mask) {{"""
        tail = "} else { current = current->next; } }"
        unique(f"{fetch} {start} return {cast} current->mem[offset]; {tail} return {zero}; }}")
        unique(f"""{update} {start}
                current->mem[offset] = {assign}; {early}
              {tail}
            struct {node} *new_block = (struct {node} *)malloc(sizeof(struct {node}));
            new_block->block_id = mask;
            new_block->mem = ({ty} *)calloc(MASK + 1, sizeof({ty}));
            new_block->mem[offset] = {assign};
            new_block->next = {head};
            {head} = new_block;
            {end}
        }}""")


def inspect(raw):
    layout(raw)
    edits = [(b"0xFFFFFFul",b"0xFFFFul"),(b"address & ~MASK",b"address & MASK"),
             (b"address & MASK",b"address + MASK"),(b"block_id == mask",b"block_id != mask"),
             (b"current = current->next",b"current = NULL"),(b"MASK + 1",b"MASK + 2"),
             (b"new_block->next = sail_tags",b"new_block->next = NULL"),
             (b"current->mem[offset] = (uint8_t) byte",b"current->mem[offset] = 0"),
             (b"return current->mem[offset]",b"return true")]
    for old,new in edits:
        check(old in raw,"missing mutation")
        try:
            layout(raw.replace(old,new))
        except ValueError as exc:
            check(str(exc)=="storage mismatch","incorrect detection")
            continue
        raise ValueError("accepted a different storage operation")
    return len(edits)


def samples():
    limit = 2**64-1
    pages = [0,1,2,0x8000000000,0xfffffffffe,0xffffffffff]
    addrs = [(p<<24)+b for p in pages for b in (0,1,2,127,4096,0x10001,0xfffffe,0xffffff)]
    inputs,answers = bytearray(),bytearray()
    data,tags = {},{}
    def snapshot(p):
        answers.extend([data.get(p,0),tags.get(p,0)])
    def drive(op,p,v):
        inputs.extend(struct.pack("<QQQ",op,p,v))
        snapshot(p)
        if op==1:
            data[p] = v&255
        if op==2:
            tags[p] = v
        for q in (p,(p+1)&limit,(p-1)&limit,p^(1<<24)):
            snapshot(q)
    for p in addrs:
        drive(0,p,0)
    for i in range(64):
        for j in range(len(addrs)):
            p = addrs[(j*17+31*i)%len(addrs)]
            drive(1,p,(p+(i*257+j)*0x100000001)&limit)
            drive(2,p,(j+i//2)%2)
    for p in addrs:
        drive(0,p,0)
    return bytes(inputs),bytes(answers)


def native(a,source,inputs):
    if a.archive:
        return read(a.archive/"probe.bin",1<<20)
    model,runtime,_,_ = policy.inputs(a.packet,a.arm)
    obj = policy.verify_folder(a.build,model,runtime)
    with TemporaryDirectory() as tmp:
        exe = policy.build.link(Path(tmp),a.gmp,source,obj,runtime,policy=True)
        result = subprocess.run([exe],input=inputs,capture_output=True,check=True,timeout=60)
        check(not result.stderr,"storage probe diagnostics")
        return result.stdout


def controls(rows):
    i = next(i for i,r in enumerate(rows) if r and r[0][0]=="R")
    j = 5147
    last = rows[j]
    op,p,v = last[0]
    check(op=="R" and rows[j-1] and len(rows)==5828,"missing first pair")
    def edit(k,row):
        return memory.serialize(rows[:k]+[row]+rows[k+1:])
    return {
        "reset":edit(j-1,[]),
        "changed-byte":edit(i,[("R",rows[i][0][1],rows[i][0][2]^1)]+rows[i][1:]),
        "wrong-block":edit(j,[("R",p^(1<<24),v)]+last[1:]),
        "missed-write":edit(j-1,[("W",addr,byte^1) if addr==p else (k,addr,byte)
                                 for k,addr,byte in rows[j-1]]),
        "wide":edit(i,[("R",0,256)]+rows[i][1:]),
        "wrap":edit(i,[("R",1<<64,0)]+rows[i][1:]),
        "missing-end":memory.serialize(rows[:-1]),
    }


def execute(a,files,runner,image,data,bad):
    if a.archive:
        return read(a.archive/"execution.txt",4096)
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        def invoke(*cmd):
            result = subprocess.run([a.lean_bin.resolve()/"lean","-j1","-s131072","-DwarningAsError=true",*cmd],
                cwd=root,env=dict(os.environ,LEAN_PATH=tmp,LEAN_NUM_THREADS="1"),
                capture_output=True,timeout=180)
            check(not result.returncode and not result.stderr,
                  "Lean runner "+(result.stdout+result.stderr)[-1600:].decode())
            return result.stdout
        for key,text in files.items():
            (root/(key+".lean")).write_text(text)
            invoke("-o",key+".olean",key+".lean")
        for name,b in {"ClosureRunner.lean":runner,"image":image,"valid":data,**bad}.items():
            (root/name).write_bytes(b)
        return invoke("--run","ClosureRunner.lean","image","valid",*bad)


def packet(a,image,data):
    rows = list(map(events,data.decode().splitlines()))
    check(memory.serialize(rows)==data,"memory order")
    bad = controls(rows)
    check(len(set([data,*bad.values()]))==1+len(bad),"redundant control")
    files = {k:(HERE/(k+".lean")).read_text() for k in MODULES}
    runner = (HERE/"ClosureRunner.lean").read_bytes()
    out = execute(a,files,runner,image,data,bad)
    check(out==b"accepted 27818\n"+b"rejected\n"*len(bad),"RAM execution "+repr(out))
    return files,bad,runner,out


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    for key in ("packet","arm","build","gmp","execution","lean-bin"):
        cli.add_argument("--"+key,type=Path,required=key in ("packet","arm","execution"))
    mode = cli.add_mutually_exclusive_group(required=True)
    for key in ("archive","out"):
        mode.add_argument("--"+key,type=Path)
    a = cli.parse_args()
    check(bool(a.lean_bin)==bool(a.out) and (a.archive or a.gmp and a.build),"supply fresh paths")
    obs = json.loads(read(a.execution/"report.json",1<<20,execution.REPORT))
    image,data = [read(a.execution/k,2<<20,obs["files"][k]) for k in ("image.txt","memory.txt")]
    driver = (HERE/"closure_storage.c").read_bytes()
    inputs,reference = samples()
    measured = native(a,driver,inputs)
    check(measured==reference,"RAM and tag probe")
    files,bad,runner,out = packet(a,image,data)
    _,runtime,_,_ = policy.inputs(a.packet,a.arm)
    info = dict(changed_loops=inspect(runtime["rts.c"]),runtime=policy.build.RUNTIME["rts.c"],
                object=policy.OBJECT,execution=execution.REPORT,probe=len(inputs)//24,driver=digest(driver),
                inputs=digest(inputs),ram=digest(data),image=digest(image),
                mutations={k:digest(v) for k,v in bad.items()})
    proof.seal(a,REPORT,files,{},info,IMPORTS,CONTROLS,
               {"ClosureRunner.lean":runner,"execution.txt":out,"probe.bin":measured})


if __name__=="__main__":
    main()
