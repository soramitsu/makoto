"""Check arbitrary RAM loops and re-execute the 4,180 measured byte traces."""
import argparse
from collections import Counter
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import concrete_memory as memory
import operand_proofs as proof
from open_operands import check,read
from operand_proofs import digest

REPORT = "65b7d551a2fcab28ec840eb899ae48909f8bf4381671d04bf2de09a4d60ed13c"
MEMORY = "bc28e7f5f81cd7fb2b468f2298a09c1bc1c465d4dd0acb43bfde4e040b6ae48c"
FILES = ["ConcreteRam","ConcreteRamRead","ConcreteRamWrite","ConcreteRamBlocks"]
IMPORTS = "import ConcreteRamRows\nopen NiuePay.ConcreteRam"
FALSE = [
    "loc 0xffffffffffffffff 1 = 1",
    "digit 0x12345678 1 = 0x34",
    "(readLoop empty 8 2 0).2 = [.read 8 0, .read 9 0]",
    "(readLoop empty 8 2 1).1 = 1",
    "(writeLoop empty 8 2 0xabcd).2 = [.write 9 0xab, .write 8 0xcd]",
    "(writeLoop empty 0xffffffffffffffff 2 0xabcd).1 0 = 0xcd",
    "(writeLoop (fun _ => 42) 8 2 0xabcd).1 10 = 0",
    "(readLoop (writeLoop empty 9 2 0xabcd).1 9 2 0).1 = 0xcdab",
    "(fastLoop (fun _ => 255) 8 8 0).toNat = 0",
    "(replay empty [.write 1 2, .read 1 0]).isSome = true",
    "(replay empty [.read 1 1]).isSome = true",
    "ordered false [.deposit 2 1 42, .fetch 2 1] = true",
]


def spans(row):
    out = []
    for op,a,b in row:
        if op=="R" and b!=0:
            raise ValueError("nonzero load requires a new corpus")
        if out:
            tag,base,n,value = out[-1]
            if tag==op and a==(base+n if tag=="W" else base-1)%(1<<64):
                out[-1] = (op,a,n+1,0) if tag=="R" else (op,base,n+1,value+(b<<(8*n)))
                continue
        out.append((op,a,1,b))
    return tuple(out)


def generate(rows):
    from itertools import groupby
    lines = ["import ConcreteRamBlocks","","namespace NiuePay.ConcreteRam",
             "set_option maxRecDepth 4096","set_option maxHeartbeats 1000000",
             "abbrev Certified := { t : List Span // ordered false t = true }",
             "def rd (a n : Nat) := Span.fetch (BitVec.ofNat 64 a) n",
             "def wr (a n x : Nat) := Span.deposit (BitVec.ofNat 64 a) n x",""]
    names = {}
    references = []
    for row,group in groupby(map(spans,rows)):
        if row not in names:
            name = f"row{len(names)}"
            items = ", ".join(f"rd {a} {n}" if k=="R" else f"wr {a} {n} {x}" for k,a,n,x in row)
            lines.append(f"def {name} : Certified := ⟨[{items}], by decide +kernel⟩")
            names[row] = name
        references.append(f"({len(list(group))}, {names[row]})")
    chunks = []
    for start in range(0,len(references),32):
        name = "chunk"+str(len(chunks))
        chunks.append(name)
        labels = ", ".join(references[start:start+32])
        lines.append(f"def {name} : List (Nat × Certified) := [{labels}]")
    lines += ["def repeated := "+" ++ ".join(chunks),
              "def recorded := repeated.flatMap (fun p => List.replicate p.1 p.2)",
              "theorem allReplayed (i : Fin recorded.length) :",
              "    Checked empty (recorded[i].val.flatMap encodedSpan) (blocks empty recorded[i].val).1 :=",
              "  nativeReplay _ recorded[i].property",
              "#print axioms allReplayed",
              "end NiuePay.ConcreteRam",""]
    return "\n".join(lines)


def decode(data):
    rows = []
    for line in data.decode("ascii").splitlines():
        cells = line.split()[2:]
        rows.append([(k,int(a),int(b)) for k,a,b in zip(cells[::3],cells[1::3],cells[2::3],strict=True)])
    check(memory.serialize(rows)==data,"RAM decoding")
    return rows


def mutations(rows):
    r = next(i for i,x in enumerate(rows) if len(x)>=2 and x[0][0]=="R")
    w = next(i for i,x in enumerate(rows) if len(x)>=2 and x[0][0]=="W")
    def edit(i,values):
        return memory.serialize(rows[:i]+[values]+rows[i+1:])
    p,q = rows[r],rows[w]
    return {
        "read-value":edit(r,[("R",p[0][1],1)]+p[1:]),
        "write-value":edit(w,[("W",q[0][1],q[0][2]^1)]+q[1:]),
        "address":edit(r,[("R",p[0][1]+1,0)]+p[1:]),
        "wrong-op":edit(w,[("R",q[0][1],q[0][2])]+q[1:]),
        "read-order":edit(r,[p[1],p[0]]+p[2:]),
        "write-order":edit(w,[q[1],q[0]]+q[2:]),
        "missing":edit(r,p[1:]),
        "duplicate":edit(w,[q[0]]+q),
        "missing-row":memory.serialize(rows[:-1]),
        "trailing":memory.serialize(rows)+b"\n"}


def executable(a,files,runner,data,bad):
    if a.archive:
        return read(a.archive/"execution.txt",4096)
    with TemporaryDirectory() as folder:
        root = Path(folder)
        lean = a.lean_bin.resolve()/"lean"
        env = dict(os.environ,LEAN_PATH=folder,LEAN_NUM_THREADS="1")
        def invoke(*args):
            result = subprocess.run([lean,"-j1","-s131072","-DwarningAsError=true",*args],cwd=root,
                                    env=env,capture_output=True,timeout=180)
            check(not result.returncode and not result.stderr,
                  "RAM interpreter "+(result.stdout+result.stderr)[-1500:].decode())
            return result.stdout
        for name,text in files.items():
            (root/(name+".lean")).write_text(text)
            invoke("-o",name+".olean",name+".lean")
        (root/"ConcreteRamRunner.lean").write_bytes(runner)
        (root/"memory.txt").write_bytes(data)
        for name,raw in bad.items():
            (root/name).write_bytes(raw)
        return invoke("--run","ConcreteRamRunner.lean","memory.txt",*bad)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--memory",required=True,type=Path)
    cli.add_argument("--lean-bin",type=Path)
    mode = cli.add_mutually_exclusive_group(required=True)
    for k in ("archive","out"):
        mode.add_argument("--"+k,type=Path)
    a = cli.parse_args()
    check(bool(a.lean_bin)==bool(a.out),"use --lean-bin with --out")
    data = read(a.memory,1<<20,MEMORY)
    counts = memory.validate(data)
    rows = decode(data)
    groups = [spans(row) for row in rows]
    check(counts==dict(accessed=513,written=166,R=3878,W=4788),"RAM coverage")
    files = {name:(proof.HERE/(name+".lean")).read_text() for name in FILES}
    files["ConcreteRamRows"] = generate(rows)
    runner = (proof.HERE/"ConcreteRamRunner.lean").read_bytes()
    bad = mutations(rows)
    check(len(set([data,*bad.values()]))==1+len(bad),"ineffective control")
    output = executable(a,files,runner,data,bad)
    check(output==b"accepted\n"+b"rejected\n"*len(bad),"unexpected interpreter output")
    info = dict(rows=len(rows),memory=MEMORY,rts=memory.policy.build.RUNTIME["rts.c"],
                object=memory.policy.OBJECT,counts=counts,spans=sum(map(len,groups)),
                longest=max(map(len,rows)),unique=len(set(groups)),
                nonzeroWrites=sum(k=="W" and b!=0 for row in rows for k,_,b in row),
                patterns=dict(Counter("".join(sorted({k for k,_,_ in row})) or "empty" for row in rows)),
                edits={k:digest(v) for k,v in bad.items()})
    print(info["rows"],"rows,",info["spans"],"spans,",counts,flush=True)
    proof.seal(a,REPORT,files,{"spans":groups},info,IMPORTS,FALSE,
               {"ConcreteRamRunner.lean":runner,"execution.txt":output,"memory.txt":data})


if __name__=="__main__":
    main()
