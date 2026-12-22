"""Linked object trials for A32 data processing, PC writes and the blocked return."""
from collections import Counter
import struct

import feature_trials as native
from effect_a32_reader import KINDS,MASK
from open_operands import check

PRE = """#include "sail.h"
#include <stdio.h>
#include <unistd.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <sys/resource.h>
#include <signal.h>
"""

MAIN = r"""
static unit apply(unsigned n, uint32_t *a, sail_int amount) {
    switch(n) {
SWITCH
        default: exit(11);
    }
}

/* The concrete User-mode stub returns Constraint_NONE, so the helper
   must reject before either of the authorized outcomes. A signal,
   another diagnostic, or a normal return fails the trial. */
static int blocked(unsigned n, uint32_t *a, sail_int amount) {
    const char *expected = "Assertion failed: src/v8_base.sail:42344.58-42344.59\n";
    int fds[2];
    if (fflush(stdout) || pipe(fds)) return 20;
    pid_t child=fork();
    if (child<0) return 21;
    if (child==0) {
        close(fds[0]);
        if (dup2(fds[1],STDERR_FILENO)<0) _exit(22);
        close(fds[1]);
        apply(n,a,amount);
        _exit(23);
    }
    close(fds[1]);
    char message[256];
    size_t len=0;
    while (len<sizeof message) {
        ssize_t bytes=read(fds[0],message+len,sizeof message-len);
        if (bytes<0) return 24;
        if (!bytes) break;
        len+=bytes;
    }
    close(fds[0]);
    int status=0;
    if (waitpid(child,&status,0)!=child || !WIFEXITED(status) ||
        WEXITSTATUS(status)!=EXIT_FAILURE) return 25;
    if (len!=strlen(expected) || memcmp(message,expected,len)) return 26;
    return 0;
}

/* Isolate one previously observed uncorrected ASR result. */
static void arithmetic_fault(int sig) {
    _exit(sig==SIGFPE?33:34);
}

static int baseline(unsigned n, uint32_t *a, sail_int amount) {
    if (fflush(stdout)) return 30;
    pid_t child=fork();
    if (child<0) return 31;
    if (!child) {
        const struct rlimit limit={0,0};
        if (setrlimit(RLIMIT_CORE,&limit) || signal(SIGFPE,arithmetic_fault)==SIG_ERR) _exit(32);
        apply(n,a,amount);
        _exit(35);
    }
    int status=0;
    if (waitpid(child,&status,0)!=child || !WIFEXITED(status) || WEXITSTATUS(status)!=33)
        return 36;
    return 0;
}

int main(void) {
    _Static_assert(GMP_NUMB_BITS==64 && sizeof zPSTATE==32*8,"model width");
    model_init();
    if (z__InitSystem(UNIT)!=UNIT || have_exception) return 10;
    sail_int amount;
    CREATE(sail_int)(&amount);
    uint32_t fields[27];
    for (;;) {
        size_t n=fread(fields,1,sizeof fields,stdin);
        if (!n && feof(stdin)) break;
        if (n!=sizeof fields) return 12;
        unsigned which=fields[0],deny=fields[1],thumb=fields[2],f=fields[3];
        zPSTATE=(struct zProcState){.znRW=1,.zM=16,.zT=thumb,.zEL=0,.zN=(f>>3)&1,
            .zZ=(f>>2)&1,.zC=(f>>1)&1,.zV=f&1};
        struct zProcState before=zPSTATE;
        z__currentCond=14;
        z__ThisInstrEnc=thumb?z__T32:z__A32;
        z__BranchTaken=false;
        z_PC=fields[4];
        for (int j=0;j<31;j++) *gprs[j]=j<15?fields[5+j]:0x12340000u+j;
        uint32_t *args=fields+20;
        mpz_set_ui(amount,fields[26]);
        if (deny) {
            int code=deny==1?blocked(which,args,amount):baseline(which,args,amount);
            if (code) return code;
            if (fputc(deny,stdout)==EOF) return 13;
            continue;
        }
        if (apply(which,args,amount)!=UNIT || have_exception) return 14;
        before.zN=zPSTATE.zN;
        before.zZ=zPSTATE.zZ;
        before.zC=zPSTATE.zC;
        before.zV=zPSTATE.zV;
        before.zT=zPSTATE.zT;
        if (memcmp(&before,&zPSTATE,sizeof before)) return 15;
        for (int j=15;j<31;j++) if (*gprs[j]!=0x12340000u+j) return 16;
        uint64_t out[21]={z_PC,zPSTATE.zN,zPSTATE.zZ,zPSTATE.zC,zPSTATE.zV,zPSTATE.zT};
        for (int j=0;j<15;j++) out[6+j]=*gprs[j];
        if (fwrite(out,1,sizeof out,stdout)!=sizeof out) return 17;
    }
    KILL(sail_int)(&amount);
    model_fini();
    return fflush(stdout)!=0;
}
"""


def harness(model,rows):
    enum = "enum zSRType { "+", ".join("zSRType_"+k for k in KINDS)+" };"
    check(("\n"+enum+"\n").encode() in model,"enum order")
    registers = ["zR"+str(i) for i in range(31)]
    check(all(("\nuint64_t "+k+";\n").encode() in model for k in registers),"GPR symbols")
    lines = [PRE,native.reset.abi(model),enum,"extern uint64_t "+",".join(registers)+";",
             "static uint64_t *const gprs[]={"+",".join("&"+k for k in registers)+"};"]
    cases = []
    for i,r in enumerate(rows):
        k = r["target"]
        proto = "unit "+k+"("+", ".join(t for *_,t in r["parameters"])+");"
        check(("\n"+proto+"\n").encode() in model,"bad ABI "+proto)
        lines.append(proto)
        args = ",".join("amount" if t=="sail_int" else f"a[{j}]"
                        for j,(*_,t) in enumerate(r["parameters"]))
        cases.append(f"        case {i}: return {k}({args});")
    lines.append(MAIN.replace("SWITCH","\n".join(cases)))
    return "\n".join(lines).encode()


def signed(x,n):
    return x-(1<<n) if (x>>(n-1))&1 else x


def plus(x,y,c):
    u = x+y+c
    v = signed(x,32)+signed(y,32)+c
    z = u&MASK
    return z,8*(z>>31)+4*(z==0)+2*(u>>32)+int(not -2**31<=v<2**31)


def shift(x,t,n,c):
    check(0<=n<256 and (t!=4 or n==1),"bad amount")
    if n==0:
        return x,c
    if t==0:
        return (x<<n)&MASK,(x<<n)>>32&1
    if t in (1,2):
        y = x if t==1 else signed(x,32)
        return (y>>n)&MASK,(y>>(n-1))&1
    if t==3:
        n %= 32
        v = ((x>>n)|(x<<(32-n)))&MASK
        return v,v>>31
    check(t==4,"bad kind")
    return (x>>1)|(c<<31),x&1


def evaluate(tree,args,regs,f,thumb,pc,repaired):
    data = regs+[ (pc + (4 if thumb else 8)) & MASK ]
    carry = f>>1&1
    def val(e):
        if type(e) is int:
            return e
        k,*xs = e
        if k=="arg":
            return args[xs[0]]
        if k=="carry":
            return carry
        if k=="pending":
            return 0
        a,*ys = map(val,xs)
        if k=="reg":
            return data[a]
        if k in ("shift","shiftC"):
            return shift(a,*ys)[int(k=="shiftC")]
        if k in ("adc","nzcv"):
            return plus(a,*ys)[int(k=="nzcv")]
        if k=="slice":
            n,v = ys
            return (v>>a)&((1<<n)-1)
        if k=="zero":
            return int(a==0)
        if k=="inv":
            return a^MASK
        if k=="pack":
            return (ys[0]<<a)|ys[1]
        b, = ys
        if k=="signed":
            return signed(b,a)
        return dict(plus=a+b,mul=a*b,band=a&b,bor=a|b,xor=a^b,equal=int(a==b))[k]
    while tree[0]=="branch":
        tree = tree[2 if val(tree[1]) else 3]
    result = regs.copy()
    route = "normal"
    for k,*xs in tree[1]:
        if k=="request":
            x,t,n,_ = map(val,xs)
            if not repaired and t==2 and n>32 and x>>31:
                return "overshift",b""
        elif k=="put":
            n,v = map(val,xs)
            result[n] = v
        elif k=="flag":
            i,b = map(val,xs)
            f = (f&~(1<<i))|(b<<i)
        elif k=="pc":
            route = "pc"
            address = val(xs[0])
            if not thumb and (address&3)==2:
                return "align",b""
            thumb |= address&1
            pc = address&~1
        elif k=="exception":
            return "blocked",b"\1"
        else:
            check(k in ("get","getC","request","sum"),"unsupported event")
    return route,struct.pack("<21Q",pc,f>>3,(f>>2)&1,(f>>1)&1,f&1,thumb,*result)


def sample(i):
    special = (0,1,MASK,0x80000000,0x7fffffff,0x80000001,0x55555555,0xaaaaaaaa)
    return special[i%8] if i%16<8 else (i*0x94d049bb+0x9e3779b9)&MASK


def cases(rows,repaired):
    inputs,expected = bytearray(),bytearray()
    results = Counter()
    details = []
    for index,r in enumerate(rows):
        limits = dict(zip([p[0] for p in r["parameters"]],r["limits"],strict=True))
        check(len(limits)<=6 and len(limits)==len(r["parameters"]),"argument count")
        def trial(i,t,n,route,edge=None):
            flags = i%16
            thumb = (i//2)%2
            regs = [sample(i+3*j) for j in range(15)]
            pc = (0xfffffffc if i%5==0 else 0x20200+i*4)
            vals = dict(n=1,m=2,a=3,s=4,dHi=5,dLo=6,d=1 if i%3==0 else 0,
                        imm32=sample(i+9),shift_n=n,shift_t=t,carry=(i//4)%2,setflags=(i//16)%2)
            if "shift_n" not in limits:
                src = 4 if "s" in limits else 2
                regs[src] = regs[src]&0xffffff00 | n
            if edge is not None:
                x,c = edge
                vals.update(d=0,m=2,s=4,setflags=1)
                flags = (flags&13)|(2*c)
                regs[2] = x
            elif route=="normal":
                if i%7==0 and limits.get("n")==15:
                    vals["n"] = 15
                if i%11==0 and limits.get("m")==15:
                    vals["m"] = 15
                if "dHi" in limits and i%7==0:
                    vals["dHi"] = vals["dLo"] = 3
                if limits.get("d")==15 and i%13==0:
                    vals["d"] = 14
            else:
                vals.update(d=15,setflags=int(route=="blocked"))
            args = [vals[k] for k in limits]
            check(all(0<=vals[k]<=v for k,v in limits.items()),"bad native parameter")
            actual,out = evaluate(r["source"],args,regs,flags,thumb,pc,repaired)
            if actual=="align":
                thumb = 1
                actual,out = evaluate(r["source"],args,regs,flags,thumb,pc,repaired)
            if actual=="overshift":
                if not results["regression"]:
                    route = actual = "regression"
                    out = bytes([2])
                else:
                    results["excluded"] += 1
                    return
            check(actual==route,"unexpected native case "+actual)
            inputs.extend(struct.pack("<27I",index,{"blocked":1,"regression":2}.get(route,0),thumb,flags,pc,
                                      *regs,*args,*([0]*(6-len(args))),n))
            details.append((len(expected),r["target"],i,route))
            expected.extend(out)
            results[route] += 1

        if "shift_t" in limits:
            for i in range(1024):
                trial(i,i//256,i%256,"normal")
            if "shift_n" in limits:
                for i in range(32):
                    trial(i,4,1,"normal")
        elif "shift_n" in limits or "request" in str(r["source"]):
            for i in range(256):
                trial(i,0,i,"normal")
        else:
            for i in range(256):
                trial(i,0,0,"normal")
        if r["target"].endswith(("_MOV_r_Op_A_txt","_MOV_rr_Op_A_txt")):
            for i in range(1025 if "shift_n" in limits else 1024):
                for m in range(8):
                    for ci in (0,1):
                        trial(i,i//256,1 if i==1024 else i%256,"normal",(sample(m),ci))
        if "exception" in str(r["source"]):
            for i in range(16):
                trial(i,i%4,i,"pc")
            trial(0,0,1,"blocked")
    return bytes(inputs),bytes(expected),results,details


def compare(raw,expected,details):
    if raw!=expected:
        j = next((j for j,(x,y) in enumerate(zip(raw,expected)) if x!=y),min(len(raw),len(expected)))
        pos,name,i,route = next(x for x in reversed(details) if x[0]<=j)
        raise ValueError(f"native disagreement {name} input {i} {route} byte {j-pos}, "
                         f"{raw[j:j+8].hex()} expected {expected[j:j+8].hex()}")
