"""Direct, whole-object experiments at the 64 SVE execution symbols."""
import struct
from collections import Counter

import feature_trials as native
from inner_effects_helpers import LENGTHS
from open_operands import check

ABI = r'''#include "sail.h"
#include <stdlib.h>
#include <stdio.h>
#include <string.h>
struct zz5vecz8z5bvz9 {
  size_t len;
  lbits *data;
};
typedef struct zz5vecz8z5bvz9 zz5vecz8z5bvz9;
extern zz5vecz8z5bvz9 z_Z;
extern zz5vecz8z5bvz9 z_P;
struct zCPTR_EL3_Type {uint64_t zbits;};
struct zZCR_EL3_Type {uint64_t zbits;};
extern struct zCPTR_EL3_Type zCPTR_EL3;
extern struct zZCR_EL3_Type zZCR_EL3;
extern int64_t zCurrentVL_read(unit);
extern bool zHaveSVE(unit);
extern unit zCheckSVEEnabled(unit);
extern void zDecodePredCount(sail_int *rop, uint64_t, sail_int);
'''
PRE = r"""
extern uint64_t zSP_EL0;
static void reg(lbits *bits, uint64_t value) {
    mpz_set_ui(*bits->bits,value);
}
static void flags(unsigned f) {
    zPSTATE.zN = (f>>3)&1;
    zPSTATE.zZ = (f>>2)&1;
    zPSTATE.zC = (f>>1)&1;
    zPSTATE.zV = f&1;
}
static void traps(void);
static void output(uint64_t x) {
    if (fwrite(&x,8,1,stdout)!=1) exit(21);
}
int main(void) {
    _Static_assert(GMP_NUMB_BITS==64, "LP64");
    model_init();
    if (z__InitSystem(UNIT)!=UNIT || have_exception || !zHaveSVE(UNIT) ||
        z_Z.len!=32 || z_P.len!=16) return 10;
    zCPTR_EL3.zbits=1<<8;
    zPSTATE=(struct zProcState){.zEL=3,.zD=1,.zA=1,.zI=1,.zF=1};
    zCheckSVEEnabled(UNIT);
    if (have_exception) return 11;
    uint64_t pc=z_PC,sp=zSP_EL0;
    for(int j=0;j<31;j++) *gprs[j]=101+j;
    for(int j=0;j<32;j++) reg(&z_Z.data[j],201+j);
    for(int j=0;j<16;j++) reg(&z_P.data[j],301+j);
    traps();
    sail_int es,number;
    CREATE(sail_int)(&es);
    CREATE(sail_int)(&number);
    uint64_t buf[32];
    unsigned char fields[10];
    for(;;) {
        size_t len=fread(fields,1,sizeof fields,stdin);
        if(!len && feof(stdin)) break;
        if(len!=sizeof fields) return 12;
        int target=fields[0],kind=fields[1],d=fields[2],size=fields[3],width=fields[4];
        int imm=fields[5],pat=fields[6],u=fields[7],nzcv=fields[8],vl=128*fields[9];
        if(kind>2 || d>=(kind==2?16:32) || vl<128 || vl>2048) return 13;
        int slot=(!kind && d==31)?0:d;
        size_t count=kind==1?32:kind==2?4:1;
        if(fread(buf,8,count,stdin)!=count) return 14;
        lbits *dst=kind==1?&z_Z.data[d]:kind==2?&z_P.data[d]:NULL;
        if(dst) mpz_import(*dst->bits,count,-1,8,0,0,buf);
        else *gprs[slot]=buf[0];
        flags(nzcv);
        struct zProcState pst=zPSTATE;
        zZCR_EL3.zbits=fields[9]-1;
        if(zCurrentVL_read(UNIT)!=vl || have_exception) return 15;
        mpz_set_ui(es,size);
        zDecodePredCount(&number,pat,es);
        if(have_exception || !mpz_fits_ulong_p(number)) return 16;
        output(mpz_get_ui(number));
        unit result;
        switch(target) {
"""
POST = r"""
          default: return 17;
        }
        if(result!=UNIT || have_exception || z_PC!=pc || zSP_EL0!=sp ||
           zCurrentVL_read(UNIT)!=vl || z_Z.len!=32 || z_P.len!=16) return 18;
        if(zPSTATE.zN>1 || zPSTATE.zZ>1 || zPSTATE.zC>1 || zPSTATE.zV>1) return 19;
        output((zPSTATE.zN<<3)|(zPSTATE.zZ<<2)|(zPSTATE.zC<<1)|zPSTATE.zV);
        flags(nzcv);
        if(memcmp(&pst,&zPSTATE,sizeof pst)!=0) return 20;
        if(dst) {
            if(mpz_sgn(*dst->bits)<0 || mpz_size(*dst->bits)>count) return 22;
            for(int j=0;j<count;j++) output(mpz_getlimbn(*dst->bits,j));
            reg(dst,(kind==1?201:301)+d);
        } else {
            output(*gprs[slot]);
            *gprs[slot]=101+slot;
        }
        for(int j=0;j<31;j++) if(*gprs[j]!=(uint64_t)(101+j)) return 23;
        for(int j=0;j<32;j++)
            if(z_Z.data[j].len!=2048 || mpz_cmp_ui(*z_Z.data[j].bits,201+j)) return 24;
        for(int j=0;j<16;j++)
            if(z_P.data[j].len!=256 || mpz_cmp_ui(*z_P.data[j].bits,301+j)) return 25;
    }
    KILL(sail_int)(&es);
    KILL(sail_int)(&number);
    model_fini();
    return fflush(stdout)!=0;
}
"""


def harness(model,rows,calls):
    lines = [ABI,native.reset.abi(model)]
    for snippet in ABI.splitlines():
        if snippet.startswith(("extern ","struct zC","struct zZ")):
            check(("\n"+snippet.removeprefix("extern ")+"\n").encode() in model,
                  "missing declaration "+snippet)
    check(b"\nzz5vecz8z5bvz9 z_P;\n" in model and b"\nzz5vecz8z5bvz9 z_Z;\n" in model and
          b"struct zz5vecz8z5bvz9 {\n  size_t len;\n  lbits *data;\n};" in model,"vector ABI")
    gprs = ["zR"+str(i) for i in range(31)]
    check(all(("\nuint64_t "+name+";\n").encode() in model for name in [*gprs,"zSP_EL0"]),
          "missing register")
    lines.extend(["extern uint64_t "+", ".join(gprs)+";",
                  "static uint64_t *const gprs[]={"+",".join("&"+k for k in gprs)+"};"])
    args = dict(VL="vl",dn="d",d="d",size="size",esize="size",ssize="width",
                imm="imm",pat="pat",is_unsigned="u",setflags="u")
    switch = []
    for i,row in enumerate(rows):
        key = row["target"]
        parameters = row["parameters"]
        declaration = "unit "+key+"("+", ".join(p[3] for p in parameters)+");"
        check(("\n"+declaration+"\n").encode() in model,"prototype "+key)
        lines.append(declaration)
        xs = ",".join(args[p[0]] for p in parameters)
        switch.append(f"          case {i}: result={key}({xs}); break;")
    return "\n".join(lines+[PRE]+switch+[POST,denied(model,rows,calls)]).encode()


def lane(n,x,delta,sat,unsigned):
    modulus = 1<<n
    if not sat:
        return (x+delta)%modulus
    lower,upper = (0,modulus-1) if unsigned else (-modulus//2,modulus//2-1)
    if not unsigned and x>upper:
        x -= modulus
    return min(upper,max(lower,x+delta))


def value(op,x,vl,d,size,width,k,imm,unsigned,flags):
    if op=="pred":
        low = sum(1<<(i*(size//8)) for i in range(k))
        preserved = x >> (vl//8) << (vl//8)
        return preserved|low,(8 if k else 6) if unsigned else flags
    delta = k*imm*(-1 if op.endswith("sub") else 1)
    if op.startswith("z"):
        v = x >> vl << vl
        mask = (1<<size)-1
        for j in range(0,vl,size):
            y = lane(size,(x>>j)&mask,delta,"q" in op,unsigned)
            v |= (y&mask)<<j
        return v,flags
    if d==31:
        return x,flags
    if op=="count":
        return delta,flags
    v = lane(width,x%(1<<width),delta,"q" in op,unsigned)
    return v%(1<<64),flags


def sample(width,i):
    hi = 1<<(width-1)
    return (0,2*hi-1,hi-1,hi,hi//2,2*hi-2,1,hi+1)[i%8]


def cases(rows,banks):
    table = {(v,w):values for v,w,values in banks}
    inputs,expected,groups = bytearray(),bytearray(),Counter()
    for index,row in enumerate(rows):
        op = row["source"]
        kind = 2 if op=="pred" else 1 if op.startswith("z") else 0
        byte_count = (8,256,32)[kind]
        width = row["width"]
        for vl in LENGTHS:
            for size in row["sizes"]:
                for pat in range(32):
                    k = table[vl,size][pat][0]
                    for i in range(8):
                        imm = (i*3+pat)%16+1
                        unsigned = i in (0,1,5,7)
                        nzcv = (i+pat)%16
                        d = (pat+i)%16 if kind==2 else 31 if i==7 else (index+pat+i)%31
                        if kind==0:
                            x = sample(width,i)
                            if width==32:
                                x |= 0xfacecafe<<32
                        elif kind==1:
                            x = sum(sample(size,i+j)<<(j*size) for j in range(2048//size))
                        else:
                            x = (1<<256)-1-i
                        inputs.extend([index,kind,d,size,width,imm,pat,int(unsigned),nzcv,vl//128])
                        inputs.extend(x.to_bytes(byte_count,"little"))
                        final,bits = value(op,x,vl,d,size,width,k,imm,unsigned,nzcv)
                        expected.extend(struct.pack("<QQ",k,bits))
                        expected.extend(final.to_bytes(byte_count,"little"))
                        groups[op] += 1
    check(sum(groups.values()) == 89600,"trial domain")
    return bytes(inputs),bytes(expected),groups



# Each child inherits the same initialized model, including sentinels.
# The parent never takes a trap and can continue the enabled run.
TRAPS = r"""
#include <unistd.h>
#include <sys/wait.h>
extern uint64_t zSP_EL3;
extern struct zexception *current_exception;
extern sail_string *throw_location;

static void traps(void) {
    _Static_assert(sizeof zPSTATE==32*8,"unexpected PSTATE");
    if(fflush(stdout)!=0 || have_exception) exit(30);
    for(int target=-1;target<64;target++) {
        pid_t child=fork();
        if(child<0) exit(31);
        if(child==0) {
            zCPTR_EL3.zbits=0;
            zZCR_EL3.zbits=0;
            flags(5);
            if(zCurrentVL_read(UNIT)!=128 || have_exception) _exit(32);
            unit result;
            switch(target) {
               case -1: result=zCheckSVEEnabled(UNIT); break;
               DISABLED
               default: _exit(33);
            }
            if(result!=UNIT || !have_exception || !current_exception ||
               current_exception->kind!=Kind_zError_ExceptionTaken ||
               current_exception->variants.zError_ExceptionTaken!=UNIT ||
               !throw_location || !*throw_location ||
               strcmp(*throw_location,"src/builtins.sail:52.4-52.33")!=0) _exit(34);
            if(z_Z.len!=32 || z_P.len!=16) _exit(35);
            for(int j=0;j<31;j++) if(*gprs[j]!=(uint64_t)(101+j)) _exit(36);
            for(int j=0;j<32;j++)
                if(z_Z.data[j].len!=2048 || mpz_cmp_ui(*z_Z.data[j].bits,201+j)) _exit(37);
            for(int j=0;j<16;j++)
                if(z_P.data[j].len!=256 || mpz_cmp_ui(*z_P.data[j].bits,301+j)) _exit(38);
            output(current_exception->kind);
            output(zESR_EL3.zbits);
            output(zELR_EL3);
            output(zSPSR_EL3.zbits);
            output(zFAR_EL3);
            output(zSP_EL0);
            output(zSP_EL3);
            output(z_PC);
            output(z__BranchTaken);
            output(zBranchtypetaken);
            if(fwrite(&zPSTATE,sizeof zPSTATE,1,stdout)!=1 || fflush(stdout)!=0) _exit(39);
            _exit(0);
        }
        int status;
        if(waitpid(child,&status,0)!=child || !WIFEXITED(status)) exit(40);
        if(WEXITSTATUS(status)) exit(WEXITSTATUS(status));
    }
}
"""


def denied(model,rows,calls):
    start = model.index(b"\nenum kind_zexception {")
    end = model.index(b"\nstatic void CREATE(zexception)",start)
    for decl in (b"struct zexception *current_exception = NULL;",b"sail_string *throw_location = NULL;",
                 b"uint64_t zSP_EL3;"):
        check(b"\n"+decl+b"\n" in model,"trap interface")
    switch = []
    for index,r in enumerate(rows):
        vl,size,width,control = next(row[8:] for row in calls if row[3]==r["target"])
        check(vl in (0,128),"wrong trap length")
        fields = dict(d=4,dn=4,pat=31,imm=1,VL=128,esize=size or 8,ssize=width,
                      is_unsigned=control,setflags=control)
        args = ",".join(str(fields[x[0]]) for x in r["parameters"])
        switch.append(f'               case {index}: result={r["target"]}({args}); break;')
    return model[start:end].decode()+TRAPS.replace("DISABLED","\n".join(switch))


def checked_traps(data):
    width = (10+32)*8
    check(len(data)==65*width and data==data[:width]*65,"different exception edge")
    exception,syndrome = struct.unpack_from("<QQ",data)
    check(exception==1 and syndrome==0x66000000,"unexpected EL3 exception")
