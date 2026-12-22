#!/usr/bin/env python3
"""Direct fixed-object trials of the SVE integer vector transfers."""
from collections import Counter
from functools import lru_cache
from hashlib import shake_256
import json
from pathlib import Path
import struct

import effect_vector as proof
import inner_effects_trials as setup
from open_operands import abi,base,check,dims,read

REPORT = "ecd6160584a1bdbf8064dc41367884470671d42488428efebff25735779414b9"
digest = proof.proof.digest
ROUNDS = 6
MASK64 = (1<<64)-1
MASK256 = (1<<256)-1


def number(u,w):
    x = u% (1<<w)
    return x-(1<<w) if x>>(w-1) else x


def reverse(x,w,k):
    return sum((x>>i & ((1<<k)-1))<<(w-i-k) for i in range(0,w,k))


def poly(a,b,k):
    value = 0
    for i in range(k):
        if b>>i & 1:
            value ^= a<<i
    return value


@lru_cache(1024)
def any_bit(p,w,vl):
    return int(any(p>>i & 1 for i in range(0,vl//8,w//8)))


def apply(k,a,b,c):
    if k=="add": return a+b
    if k=="sub": return a-b
    if k=="mul": return a*b
    if k=="ediv": return a//b
    if k=="emod": return a%b
    if k=="bits": return a% (1<<b)
    if k=="integer": return a% (1<<b) if c else number(a,b)
    if k=="sat":
        edge = 1<<(b-1+int(bool(c)))
        return max(0 if c else -edge,min(a,edge-1))% (1<<b)
    if k=="shr": return a>>b
    if k=="shl": return a<<b
    if k=="even": return int(a%2==0)
    if k=="shiftSat": return min(b+1,max(-b-1,a))
    if k=="pair": return ((a%(1<<c))<<c) | b%(1<<c)
    if k=="active": return a>>(c*(b//8)) & 1
    if k=="any": return any_bit(a,b,c)
    if k=="ge": return int(a>=b)
    if k=="less": return int(a<b)
    if k in ("lnot","isZero"): return int(not a)
    if k=="min": return min(a,b)
    if k=="max": return max(a,b)
    if k=="neg": return -a
    if k=="abs": return abs(a)
    if k=="and": return a&b
    if k=="or": return a|b
    if k=="xor": return a^b
    if k=="complement": return a^((1<<b)-1)
    if k=="ones": return (1<<a)-1
    if k=="pop": return a.bit_count()
    if k=="reverse": return reverse(a,b,c)
    if k=="poly": return poly(a,b,c)
    if k=="clz": return b-a.bit_length()
    if k=="cls": return b-1-(((a>>1)^a)% (1<<(b-1))).bit_length()
    raise ValueError("unexpected operator "+k)


def transfer(plan,args,bank,pred):
    dest,esize,wide,_,term = plan
    vl,step = args[0],args[esize]*(1+wide)
    check(vl%step==0,"truncated register")
    dst = bank[args[dest]%4]
    def run(t):
        if isinstance(t,int):
            return t
        op = t[0]
        if op=="arg":
            return args[t[1]]
        if op=="lane":
            return lane
        if op=="previous":
            return dst>>(lane*step) & mask
        left = run(t[1])
        if op=="cond":
            return run(t[2] if left else t[3])
        right = run(t[2]) if len(t)>2 else 0
        last = run(t[3]) if len(t)>3 else 0
        if op=="z":
            check(right>=0 and (right+1)*last<=vl,"out-of-range native operand")
            return bank[left%4]>>(right*last) & ((1<<last)-1)
        if op=="p":
            return pred & ((1<<right)-1)
        if op=="x":
            return 0 if left==31 else ((bank[left%4]+left)&MASK64)% (1<<right)
        return apply(op,left,right,last)
    value = dst>>vl<<vl
    mask = (1<<step)-1
    for lane in range(vl//step):
        value |= (run(term)&mask)<<(lane*step)
    return value


def arguments(row,vl,size,j):
    controls = {"is_unsigned":j%2,"sub_op":j%2,"merging":j%2}
    regs = {"d":0,"dn":0,"da":0,"a":3,"n":1,"m":2,"g":3,"v":3}
    params = row["parameters"]
    args = []
    for name,_,_,carrier in params:
        if name=="VL":
            x = vl
        elif name=="esize":
            x = size
        elif name in regs:
            choices = row["domain"][name]
            slot = (regs[name]+j*4,0,len(choices)-1)[j%3]
            x = choices[slot%len(choices)]
        elif name in controls:
            x = controls[name]
        elif name=="index":
            ds = row["domain"][name]
            x = ds[(0,len(ds)-1,len(ds)//2,j,2*j,3*j)[j]%len(ds)]
        elif name in ("imm","imm1","imm2"):
            x = (0,1,-1,127,-128,255)[(j+int(name=="imm2"))%ROUNDS]
            if carrier=="sbits":
                x %= 1<<size
        elif name=="shift":
            left = row["target"].split("_")[1]
            start = int(not (left in ("LSL","SLI") or "SHL" in left))
            x = (0,1,size-1,size//2,2,size-2)[j]+start
        else:
            x, = row["domain"][name]
        if name in row["domain"]:
            check(x in row["domain"][name],"trial argument domain")
        args.append(x)
    return args


def cases(rows):
    for idx,row in enumerate(rows):
        dm = row["domain"]
        for w in dm["esize"]:
            if "swsize" in dm and w%dm["swsize"][0]:
                continue
            for vl in dm["VL"]:
                for j in range(ROUNDS):
                    seed = struct.pack("<4H",idx,w,vl,j)
                    r = shake_256(seed).digest(1056)
                    bank = [int.from_bytes(r[n:n+256],"little") for n in range(0,1024,256)]
                    pred = [0,MASK256,1,1<<((vl-w)//8),MASK256//3,
                            int.from_bytes(r[1024:],"little")][j]
                    if j in (1,3):
                        sample = (1<<(w-1)) if j==1 else (1<<w)-1
                        bank[0] = sum(sample<<k for k in range(0,2048,w))
                    yield idx,row,arguments(row,vl,w,j),j,bank,pred


def records(rows):
    inputs,expected = bytearray(),bytearray()
    labels = []
    for idx,r,args,j,bank,pred in cases(rows):
        signed = [number(x,64) for x in args]
        size = args[r["source"][1]]
        dest = args[r["source"][0]]
        fields = [idx,dest,size,(idx+j)%16]+signed+[0]*(8-len(args))
        inputs.extend(struct.pack("<12q",*fields))
        for z in bank:
            inputs.extend(z.to_bytes(256,"little"))
        inputs.extend(pred.to_bytes(32,"little"))
        out = transfer(r["source"],args,bank,pred)
        expected.extend(out.to_bytes(256,"little"))
        labels.append((r["target"],size,args,j))
    return bytes(inputs),bytes(expected),labels


BODY = r"""
    sail_int nums[8];
    for(int j=0;j<8;j++) CREATE(sail_int)(&nums[j]);
    mpz_t bank[4], pred;
    for(int j=0;j<4;j++) mpz_init(bank[j]);
    mpz_init(pred);
    int64_t fields[12];
    uint64_t storage[132];
    for(;;) {
        size_t len=fread(fields,1,sizeof fields,stdin);
        if(!len && feof(stdin)) break;
        if(len!=sizeof fields || fread(storage,1,sizeof storage,stdin)!=sizeof storage) return 12;
        int target=fields[0],d=fields[1],w=fields[2];
        const int64_t *a=fields+4;
        if(d<0 || d>=32 || a[0]<128 || a[0]>2048) return 13;
        for(int j=0;j<4;j++) mpz_import(bank[j],32,-1,8,0,0,storage+j*32);
        mpz_import(pred,4,-1,8,0,0,storage+128);
        for(int j=0;j<31;j++) *gprs[j]=storage[(j%4)*32]+j;
        for(int j=0;j<32;j++) mpz_set(*z_Z.data[j].bits,bank[j%4]);
        for(int j=0;j<16;j++) mpz_set(*z_P.data[j].bits,pred);
        for(int j=0;j<8;j++) mpz_set_si(nums[j],a[j]);
        flags(fields[3]);
        struct zProcState pst=zPSTATE;
        zZCR_EL3.zbits=(a[0]/128)-1;
        if(zCurrentVL_read(UNIT)!=a[0] || have_exception) return 14;
        unit result=invoke(target,a,w,nums);
        if(result!=UNIT || have_exception || z_PC!=pc || zSP_EL0!=sp ||
           zCurrentVL_read(UNIT)!=a[0] || z_Z.len!=32 || z_P.len!=16) return 15;
        if(memcmp(&pst,&zPSTATE,sizeof pst)!=0) return 16;
        for(int j=0;j<31;j++) if(*gprs[j]!=storage[(j%4)*32]+j) return 17;
        for(int j=0;j<32;j++)
            if(z_Z.data[j].len!=2048 || (j!=d && mpz_cmp(*z_Z.data[j].bits,bank[j%4]))) return 18;
        for(int j=0;j<16;j++)
            if(z_P.data[j].len!=256 || mpz_cmp(*z_P.data[j].bits,pred)) return 19;
        if(mpz_sgn(*z_Z.data[d].bits)<0 || mpz_size(*z_Z.data[d].bits)>32) return 20;
        for(int j=0;j<32;j++) output(mpz_getlimbn(*z_Z.data[d].bits,j));
    }
    mpz_clear(pred);
    for(int j=0;j<4;j++) mpz_clear(bank[j]);
    for(int j=0;j<8;j++) KILL(sail_int)(&nums[j]);
    model_fini();
    return fflush(stdout)!=0;
}
"""


def harness(model,rows):
    gprs = ["zR"+str(i) for i in range(31)]
    check(all(("\nuint64_t "+name+";\n").encode() in model for name in [*gprs,"zSP_EL0"]),
          "register declaration")
    lines = [setup.ABI,setup.native.reset.abi(model),"extern uint64_t "+", ".join(gprs)+";",
             "static uint64_t *const gprs[]={"+",".join("&"+k for k in gprs)+"};"]
    calls = ["static unit invoke(int target,const int64_t *a,int w,sail_int *nums) {",
             "switch(target) {"]
    disabled = []
    for i,r in enumerate(rows):
        name,params = r["target"],r["parameters"]
        decl = "unit "+name+"("+", ".join(p[3] for p in params)+");"
        check(("\n"+decl+"\n").encode() in model,"trial prototype "+name)
        lines.append(decl)
        args = []
        for n,(_,_,_,carrier) in enumerate(params):
            if carrier=="sail_int":
                args.append(f"nums[{n}]")
            elif carrier=="sbits":
                args.append(f"(sbits){{(uint64_t)w,(uint64_t)a[{n}]}}")
            else:
                check(carrier in ("bool","int64_t"),"unsupported ABI")
                args.append(f"a[{n}]")
        calls.append(f"case {i}: return {name}("+",".join(args)+");")
        dm = r["domain"]
        width = max(dm["esize"])
        fields = arguments(r,128,width,0)
        disabled.append("case "+str(i)+": { const int64_t a[8]={"+",".join(map(str,fields))+
                        "}; sail_int nums[8]; for(int i=0;i<8;i++) { CREATE(sail_int)(&nums[i]);"
                        " mpz_set_si(nums[i],a[i]); } result=invoke(target,a,"+str(width)+",nums);"
                        " for(int i=0;i<8;i++) KILL(sail_int)(&nums[i]); break; }")
    calls.append("default: exit(41); } }")
    traps = setup.TRAPS.replace("target<64","target<"+str(len(rows))).replace(
        "DISABLED","\n".join(disabled))
    start = model.index(b"\nenum kind_zexception {")
    end = model.index(b"\nstatic void CREATE(zexception)",start)
    return "\n".join(lines+calls+[setup.PRE.split("    sail_int es,number;")[0],
                                  BODY,model[start:end].decode(),traps]).encode()


def verify(trapped,observed,expected,labels):
    n = len({name for name,*_ in labels})
    size = 42*8
    check(len(trapped)==(n+1)*size and trapped==trapped[:size]*(n+1),"trap mismatch")
    check(struct.unpack_from("<QQ",trapped)==(1,0x66000000),"trap kind or syndrome")
    check(len(expected)==len(observed)==256*len(labels),"wrong record count")
    if observed!=expected:
        i = next(i for i,(a,b) in enumerate(zip(observed,expected)) if a!=b)
        raise ValueError("native destination mismatch at "+str(labels[i//256]))


def mutations(trapped,observed,expected,labels):
    cases = []
    def flip(b,i):
        return b[:i]+bytes([b[i]^1])+b[i+1:]
    for key,t,b in (("low",trapped,flip(observed,0)),("upper",trapped,flip(observed,255)),
                    ("last",trapped,flip(observed,len(observed)-1)),
                    ("omitted",trapped,observed[:-256]),("trap",flip(trapped,344),observed)):
        try:
            verify(t,b,expected,labels)
        except ValueError:
            cases.append(key)
            continue
        raise ValueError("ineffective native control "+key)
    return cases


def run(a):
    parent,bundle = dims.pinned(a.vector,proof.REPORT)
    rows = json.loads(bundle["rows.json"])
    check(parent["model"]==abi.dec.MODEL and len(rows)==parent["targets"]==281,
          "different proof inputs")
    model = read(a.arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",512<<20,abi.dec.MODEL)
    driver = harness(model,rows)
    runtime = base.values.runtime(a.packet)
    inputs,expected,labels = records(rows)
    check(len(labels)==27540 and len({k for k,*_ in labels})==len(rows),"incomplete trials")
    if a.archive:
        program = json.loads(read(a.archive/"report.json",1<<20,REPORT))["executable"]
        trapped = read(a.archive/"traps.bin",1<<20)
        observed = read(a.archive/"observed.bin",16<<20)
    else:
        check(a.object and a.gmp,"--out needs --object and --gmp")
        raw,program = setup.native.run(a.packet,a.object,a.gmp.resolve(),a.clang.resolve(),driver,inputs)
        border = (len(rows)+1)*42*8
        trapped,observed = raw[:border],raw[border:]
    verify(trapped,observed,expected,labels)
    controls = mutations(trapped,observed,expected,labels)
    data = {"traps.bin":trapped,"observed.bin":observed,"driver.c":driver}
    widths = Counter(str(r[1]) for r in labels)
    report = dict(vector=proof.REPORT,model=abi.dec.MODEL,object=setup.native.OBJECT,
                  targets=len(rows),calls=len(labels),widths=widths,disabled=len(rows),
                  controls=controls,inputs=digest(inputs),runtime=runtime,executable=program,
                  files={k:digest(b) for k,b in data.items()})
    data["report.json"] = proof.proof.serialized(report)
    pin = digest(data["report.json"])
    print("Vector native",pin,len(labels),"enabled,",len(rows),"disabled,",len(controls),"controls")
    check(pin==REPORT,"vector-native pin")
    if a.archive:
        check({f.name for f in a.archive.iterdir()}==data.keys(),"vector trial inventory")
        for k,v in data.items():
            check(read(a.archive/k,16<<20)==v,"changed "+k)
    else:
        a.out.mkdir(parents=True,exist_ok=False)
        for k,v in data.items():
            (a.out/k).write_bytes(v)


def main():
    import argparse
    p = argparse.ArgumentParser(description=__doc__)
    for k in ("packet","arm","vector"):
        p.add_argument("--"+k,type=Path,required=True)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--archive",type=Path)
    mode.add_argument("--out",type=Path)
    p.add_argument("--object",type=Path)
    p.add_argument("--gmp",type=Path)
    p.add_argument("--clang",type=Path,default=Path("/usr/bin/clang"))
    run(p.parse_args())


if __name__=="__main__":
    main()
