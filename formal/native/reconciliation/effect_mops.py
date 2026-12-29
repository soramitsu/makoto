"""Separate positive block-size candidate for the four MOPS execution bodies."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import struct
from tempfile import TemporaryDirectory

import effect_graph as graph
import terminal_boot as native
import operand_proofs as proof
import execution_dimensions as dims
from execution_dimensions import abi, parent as base, check, read

REPORT = "25036edcee6e11f3d6ce40733b5f9a7aa0a076f6d57802892346b98ca87f7d48"
TARGETS = ["zexecute_aarch64_instrs_memory_mcpymset_"+x for x in ("cpy","cpyf","set","setg")]
CHOICES = ["zCPYSizzeChoice","zSETSizzeChoice"]
PRE = r"""
#include "sail.h"
#include "sail_failure.h"
#include <stdio.h>
#include <stdlib.h>
#include <setjmp.h>
extern void model_init(void), model_fini(void);
extern bool have_exception;
static int candidate;
static unsigned ticks, checks;
static jmp_buf stop;
static void event(uint64_t kind,uint64_t a,uint64_t b,uint64_t c) {
    const uint64_t row[]={kind,a,b,c};
    if (fwrite(row,sizeof row,1,stdout)!=1) exit(10);
}
"""

DRIVER = r"""
static void selected(sail_int *n, unsigned align) {
    if (++ticks>128 || have_exception || mpz_sgn(*n)<0 || mpz_cmp_ui(*n,16)>0) exit(11);
    event(1,mpz_get_ui(*n),align,0);
}
static void copyChoice(sail_int *n,uint64_t to,uint64_t from,uint64_t size) {
    if (candidate) new_zCPYSizzeChoice(n,to,from,size);
    else zCPYSizzeChoice(n,to,from,size);
    selected(n,1);
}
static void setChoice(sail_int *n,uint64_t to,uint64_t size,sail_int align) {
    if (candidate) new_zSETSizzeChoice(n,to,size,align);
    else zSETSizzeChoice(n,to,size,align);
    selected(n,mpz_get_ui(align));
}
static void getByte(lbits *x, uint64_t a,sail_int b) {
    if (mpz_cmp_ui(b,1)) exit(12);
    uint64_t v = (a*37 + 23) & 255;
    CONVERT_OF(lbits, fbits)(x,v,8,true);
    event(2,a,1,v);
}
static unit putBlock(uint64_t a,sail_int b,lbits x) {
    if (mpz_sgn(b)==0) {
        /* Intercept the invalid call before alignment by zero. */
        event(8,a,0,x.len);
        longjmp(stop,2);
    }
    if (mpz_cmp_ui(b,1) && mpz_cmp_ui(b,16)) exit(13);
    lbits address;
    CREATE(lbits)(&address);
    CONVERT_OF(lbits, fbits)(&address,a,64,true);
    bool ok = zIsAligned__1(address,b);
    KILL(lbits)(&address);
    if (!ok || have_exception || x.len != 8*mpz_get_ui(b)) exit(14);
    unsigned v = mpz_get_ui(*x.bits)&255;
    for (unsigned i=0;i<x.len;i++)
        if (mpz_tstbit(*x.bits,i)!=((v>>(i%8))&1)) exit(15);
    event(3,a,mpz_get_ui(b),v);
    return UNIT;
}
static unit tagBlock(uint64_t a,uint64_t v) {
    event(4,a,v,0);
    return UNIT;
}
static unit setX(sail_int r, int64_t w, sbits v) {
    if (w!=64 || v.len!=64) exit(16);
    event(5,mpz_get_ui(r),v.bits,w);
    return UNIT;
}
static unit assertion(bool pass,const char *location) {
    checks++;
    if (!pass) {
        unsigned line = 0;
        if (sscanf(location,"src/instrs64.sail:%u.",&line)!=1) exit(17);
        event(7,line,0,0);
        longjmp(stop,1);
    }
    return UNIT;
}
#define zCPYSizzeChoice copyChoice
#define zSETSizzeChoice setChoice
#define zMem_read(p,a,b,desc) getByte(p,a,b)
#define zMem_set(a,b,desc,data) putBlock(a,b,data)
#define zAArch64_MemTag_set(a,desc,v) tagBlock(a,v)
#define zX_set setX
#define sail_assert assertion
"""

MAIN = r"""
int main(void) {
    model_init();
    uint64_t f[7];
    for (;;) {
        size_t count = fread(f,1,sizeof f,stdin);
        if (count==0 && feof(stdin)) break;
        if (count!=sizeof f || have_exception) return 21;
        ticks=0;
        checks=0;
        candidate=f[0];
        int status=setjmp(stop);
        if (!status) {
            switch(f[1]) {
              CASES
              default: return 22;
            }
        }
        event(9,status,ticks,checks);
        if (have_exception) return 23;
    }
    model_fini();
    return fflush(stdout)!=0;
}
"""


def patches(model,spans):
    chunks = []
    rebuilt = []
    source = model
    # Emit a unified diff with original file line numbers and exact context.
    for i,name in enumerate(CHOICES):
        block = model[spans[name]].decode()
        var = ("zghz329000","zghz329011")[i]
        old = f"CONVERT_OF(sail_int, mach_int)(&{var}, INT64_C(0));"
        new = (old.replace("INT64_C(0)","INT64_C(1)") if i==0 else
               f"COPY(sail_int)(&{var}, zAlignSizze);")
        check(block.count(old)==1 and block.count(name)==1,"unrecognized size choice")
        before = block.splitlines(keepends=True)
        row = block[:block.index(old)].count("\n")
        n = model.count(b"\n",0,spans[name].start)+row+1
        check(before[row].strip()==old and model.count(old.encode())==1,"change location")
        source = source.replace(old.encode(),new.encode(),1)
        candidate = block.replace(old,new)
        rebuilt.append(candidate.replace(name,"new_"+name))
        rows = before[row-3:row+4]
        check(len(rows)==7,"patch context")
        chunks.append(f"@@ -{n-3},7 +{n-3},7 @@\n")
        chunks.extend(" "+x for x in rows[:3])
        chunks.extend(("-"+rows[3],"+"+rows[3].replace(old,new)))
        chunks.extend(" "+x for x in rows[4:])
    diff = "--- a/armv9.c\n+++ b/armv9.c\n"+"".join(chunks)
    return diff.encode(),proof.digest(source),rebuilt


def loops(body):
    result = []
    off = 0
    while match:=re.search(r"while_(\d+): ;",body[off:]):
        start = off+match.start()
        end = re.search(r"goto while_"+match[1]+r";\s*}\s*wend_\d+: ;",body[start:])
        check(end,"unclosed loop")
        off = start+end.end()
        result.append(body[start:off])
    check(len(result)==2,"wrong MOPS variants")
    return result


def fragment(i,body):
    labels = re.findall(r"(while_\d+|wend_\d+): ;",body)
    begin,last = labels[0],labels[-1]
    escape, = set(re.findall(r"goto (end_block_exception_\d+);",body))
    g1,g2 = sorted(set(re.findall(r"zgsz3\d+",body)) -
                   set(re.findall(r"\b\w+ (zgsz3\d+);",body)))
    lines = [f"static void run{i}(const uint64_t *f) {{",
             f"__label__ {begin}, {last}, {escape};",
             f"bool {g1}; unit {g2};",
             "int64_t zd=0, zn=1, zs=2;",
             "uint64_t ztoaddress=f[2],zfromaddress=f[3],znzzcv=f[6],zdata=167;",
             "uint64_t ztag=0,ztagaddr=0;",
             "enum zMOPSStage zstage=zMOPSStage_Main;"]
    mode = "cpy" if i<4 else "set"
    lines.append(f"uint64_t z{mode}sizze=f[4], zstage{mode}sizze=f[5];")
    if i<4:
        n = (117426,117733)[i//2]
        lines.extend([f"mpz_set_ui(zghz3{n},1);",
                      f"CONVERT_OF(lbits, fbits)(&zghz3{n+1},0,8,true);"])
    lines.extend([body,f"if(zstage{mode}sizze!=0) exit(24);",
                  f"event(6,ztoaddress,zfromaddress,z{mode}sizze);",
                  f"return; {escape}: ; exit(25);","}"])
    return "\n".join(lines)


def harness(model,spans,updated):
    blocks = [x for k in TARGETS for x in loops(model[spans[k]].decode())]
    code = "\n".join(fragment(i,b) for i,b in enumerate(blocks))
    required = set(re.findall(r"\bzghz3\d+",code+"".join(updated)))
    declarations = [f"extern {ty} {v};" for ty,v in re.findall(
        r"^(sail_int|lbits) (zghz3\d+);$",model.decode(),re.M) if v in required]
    types = "zneq_int z__id zneq_anyzIEMOPSStagez5zK zinteger_subrange zAArch64_AllocationTagFromAddress zfdiv_int zCPYSizzeChoice zSETSizzeChoice zIsAligned__1".split()
    for name in types:
        i=model.index(b" "+name.encode()+b"(")
        proto=model[model.rfind(b"\n",0,i)+1:model.index(b"\n",i)]
        declarations.append(proto.decode())
    i=model.index(b"enum zMOPSStage {")
    enum=model[i:model.index(b"};",i)+2]
    cases = "\n".join(f"case {i}:run{i}(f);break;" for i in range(8))
    return ("\n".join([PRE,enum.decode(),*declarations,*updated,DRIVER,code,
                       MAIN.replace("CASES",cases)])).encode()



def records():
    inputs,expected = bytearray(),bytearray()
    metrics = Counter()
    def words(*row):
        return struct.pack("<"+"Q"*len(row),*(v%(1<<64) for v in row))
    def event(kind,x,y=0,z=0):
        expected.extend(words(kind,x,y,z))
    for i,reverse,line in [(0,False,7947),(0,True,7956),(1,False,7973),(1,True,7979),
                           (2,False,9010),(3,False,9031),*( (j,False,0) for j in range(4,8))]:
        step = 16 if i>=6 else 1
        signed = i%2==0
        negative = signed and not reverse
        for count in (0,1,2,3,7,8,9,15,16,17,31,32,33,63,64):
            for residual in (0,1,3):
                for new in (0,1):
                    extent = (count+residual)*step
                    size = -extent if negative else extent
                    stage = (-1 if negative else 1)*count*step
                    dst = 0xa00000000004000+(extent if negative or reverse and not signed else 0)
                    src = 8192+(extent if i<4 and (negative or reverse and not signed) else 0)
                    inputs.extend(words(new,i,dst,src,size,stage,8 if reverse else 0))
                    status = 0
                    metrics["trials"]+=1
                    for _ in range(count):
                        event(1,new*step,step)
                        offset = size if negative else (size-step if signed else -step) if reverse else 0
                        addr = dst+offset
                        if not new:
                            status = 1 if line else 2
                            metrics["badSlice" if line else "zeroStore"]+=1
                            event(7,line) if line else event(8,addr)
                            break
                        metrics["blocks"]+=1
                        v = 167
                        if i<4:
                            v = ((src+offset)*37+23)&255
                            event(2,src+offset,1,v)
                        event(3,addr,step,v)
                        if i>=6:
                            event(4,addr,(addr>>56)&15)
                            metrics["tags"]+=1
                        size += step if negative else -step
                        event(5,1,size,64)
                        if not signed:
                            dst += -step if reverse else step
                            event(5,0,dst,64)
                            if i<4:
                                src += -step if reverse else step
                                event(5,2,src,64)
                    if not status:
                        event(6,dst,src,size)
                    ticks = 1 if status else count
                    event(9,status,ticks,ticks*(2+int(i>=6 or (2<=i<4 and new))))
    return bytes(inputs),bytes(expected),metrics



def nodes(x,kind):
    if isinstance(x,list) and x:
        if x[0]==kind:
            yield x
        else:
            for y in x:
                yield from nodes(y,kind)


def bind(program,i):
    rows = []
    for j,loop in enumerate(nodes(program,"loop")):
        calls = list(nodes(loop[6],"call"))
        name = CHOICES[int(i>=2)]
        size = ["reply",calls[0][1]]
        check(calls[0][2]==name and (i<2 or calls[0][3][-1]==(16 if i==3 else 1)),"choice")
        carry = ["carry",loop[1],0]
        amount = ["UInt" if j else "SInt",carry]
        limits = [["<=",size,amount if j else ["*",-1,amount]]]
        if not i and not j:
            limits.append(["<=",size,amount])
        end = ["-",["*",size,8],1]
        bounds = [["andThen",["<=",0,end],["<",end,8]]]*2 if i<2 else [[">=",["*",size,8],0]]
        nested = list(nodes(loop[6],"loop"))
        if i==3:
            bounds.insert(0,["==",["slice",size,3,0],0])
            check(len(nested)==1 and nested[0][5]==[["DIV",size,16]],"granule counter")
        else:
            check(not nested,"nested loop")
        checks = [x[3][0] for x in calls if x[2]=="assert"]
        check(sorted(checks)==sorted(limits+bounds),"block size restrictions")
        for op in ("zMem_read","zMem_set"):
            observed = [x[3][1] for x in calls if x[2]==op]
            count = 0 if i>=2 and op=="zMem_read" else 1+int(i==0)
            check(observed==[size]*count,"memory width")
        rows.append([loop[1],size,checks,[x[2] for x in calls]])
    check(len(rows)==2,"missing variant")
    return rows


def alignment(model,spans):
    chain = {
        "zMem_set":["zispair = false;","zMem_set__2(zaddress, zsizze, zaccdesc, zispair,"],
        "zMem_set__2":["else {  COPY(sail_int)(&zghz313525, zsizze);",
                       "COPY(sail_int)(&zghz313526, zghz313525);","zIsAligned__1(zghz313786, zghz313526)"],
        "zIsAligned__1":["zAlign_bits(&zghz32651, zx, zy)"],
        "zAlign_bits":["zAlign_int(&zghz3164, zghz3167, zy)"],
        "zAlign_int":["zfdiv_int(&zghz3163, zx, zy)"],
        "zfdiv_int":["else {  tdiv_int((*(&zcbz35)), zn, zm);"],
    }
    for fn,parts in chain.items():
        x = model[spans[fn]].decode()
        for part in parts:
            check(part in x,"alignment chain "+fn)
            x = x.split(part,1)[1]
    return chain


def premises(a,model,spans,runtime):
    src = a.packet/"inputs/new/arm-v9.4-a"
    pins = dict(abi.source.pin.arm(src,"new")[0]["inputs"])
    terms = {
        "src/stubs.sail": [
            "function CPYSizeChoice (toaddress, fromaddress, cpysize) = {\n    return(__UNKNOWN_integer())",
            "function SETSizeChoice (toaddress, setsize, AlignSize) = {\n    return(__UNKNOWN_integer())"],
        "src/v8_base.sail": [
            "let ispair : bool = false;",
            "let 'alignment = if ispair then halfsize else size;",
            "aligned : bool = IsAligned__1(address, alignment);",
            "function IsAligned__1 (x, y) = {\n    return(x == Align(x, y))"],
        "src/prelude.sail": [
            "function Align_bits(x, y) = Slice(Align_int(unsigned(x), y), 0, sizeof('n))",
            "function Align_int(x, y) = (DIV(x, y) * y)"],
    }
    for k,lst in terms.items():
        text = read(src/k,12<<20,pins[k]).decode()
        check(all(x in text for x in lst),"Sail alignment or choice "+k)
    for k,n in zip(TARGETS[:2],(117426,117733),strict=True):
        body = model[spans[k]].decode()
        check(f"CONVERT_OF(sail_int, mach_int)(&zghz3{n}, INT64_C(1));" in body,"copy buffer")
    division = model[spans["zfdiv_int"]].decode()
    for sign,var in (("gt",14),("lt",8)):
        check(f"(&zghz3{var}, INT64_C(0));" in division and
              f"{sign}(zm, zghz3{var});" in division,"division sign dispatch")
    with TemporaryDirectory() as tmp:
        lib = Path(tmp)/"lib"
        native.gen.stage_library(a.packet/"inputs/releases/sail-0.19.tbz",lib)
        text = read(lib/"sail.c",2<<20,runtime["source"]).decode()
        check("void tdiv_int(sail_int *rop, const sail_int op1, const sail_int op2)\n"
              "{\n  mpz_tdiv_q(*rop, op1, op2);" in text,"runtime division")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("packet","arm","inner","values","object","gmp","lean-bin"):
        parser.add_argument("--"+key,type=Path,required=key in ("packet","arm","inner","values"))
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--out",type=Path)
    group.add_argument("--archive",type=Path)
    a = parser.parse_args()
    check(bool(a.out)==bool(a.lean_bin),"use --lean-bin with --out")
    _,tables = dims.pinned(a.values,graph.VALUE_REPORT)
    programs = json.loads(tables["targets.json"])
    rows = {k:bind(programs[k],i) for i,k in enumerate(TARGETS)}
    sigs,labels,_,_ = graph.inputs(a)
    sites = [(i,r) for i,r in enumerate(labels) if r[2] in TARGETS]
    check(len(sites)==40 and all(len(sigs[k]["parameters"])==5 for k in TARGETS),"coverage")
    model = read(a.arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",512<<20,abi.dec.MODEL)
    spans = abi.census.index(model)
    chain = alignment(model,spans)
    diff,pin,updated = patches(model,spans)
    driver = harness(model,spans,updated)
    inputs,expected,counts = records()
    runtime = base.values.runtime(a.packet)
    premises(a,model,spans,runtime)
    if a.archive:
        observed = read(a.archive/"observed.bin",4<<20)
        binary = json.loads(read(a.archive/"report.json",1<<20,REPORT))["executable"]
    else:
        check(a.object and a.gmp,"supply --object and --gmp")
        observed,binary = native.run(a.packet,a.object,a.gmp.resolve(),Path("/usr/bin/clang"),driver,inputs)
    check(observed==expected,"MOPS event sequence")
    info = dict(model=abi.dec.MODEL,values=graph.VALUE_REPORT,object=native.OBJECT,runtime=runtime,
                executable=binary,inputs=proof.digest(inputs),counts=counts,patched=pin,
                records=len(observed)//32,calls=len(sites),positions=5*len(sites))
    docs = dict(targets=TARGETS,sites=sites,variants=rows,alignment=chain)
    blobs = {"driver.c":driver,"observed.bin":observed,"choices.patch":diff}
    files = {"EffectMopsChoice":(proof.HERE/"EffectMopsChoice.lean").read_text()}
    controls = ["0 ≤ (0:Int)*8-1","(1:Int)%16 = 0","(8:Int)%16 = 0","(16:Int)/16 = 2",
                "(1:Int)/16*16 = 1","(2:Int)*8-1 < 8"]
    proof.seal(a,REPORT,files,docs,info,"import EffectMopsChoice",controls,blobs)


if __name__=="__main__":
    main()
