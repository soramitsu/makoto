"""Native observations for the deferred vector bodies."""
from hashlib import shake_256
from math import isqrt
import struct

import effect_vector_trials as vector
from open_operands import check

setup = vector.setup
SP = 0xA91521470C39FFDA


def args(row,vl,w,j):
    domain = row["domain"]
    d = (0,0,31,2)[j%4]
    last = row["source"] in ("copyX","duplicateX") and j%4==1
    m = 0 if j==2 else 2
    n = 31 if last else (d if j==3 else 1)
    fields = dict(VL=vl,d=d,dn=d,g=3,n=n,m=m,esize=w,isBefore=j%2,
                  is_unsigned=j%2,rot=(1,w,0,w-1,w//2)[j%5],
                  index=j%(128//w),imm=j%len(domain.get("imm",[0])),
                  s_esize=domain.get("s_esize",[0])[0])
    for k,limits in domain.items():
        check(fields[k] in limits,"bad sample "+k)
    return [fields[p[0]] for p in row["parameters"]]


def estimate(root,x):
    a = x>>23
    if a < (128 if root else 256):
        return (1<<32)-1
    if root:
        factor = 2*a+1 if a<256 else 2*(a|1)
        b = isqrt(((1<<28)-1)//factor)
    else:
        b = (1<<19)//(2*a+1)
    return ((b+1)//2)<<23


def transfer(mode,params,bank,p):
    vl,d,w,k,*extra = params
    old = bank[d%4]
    mask = (1<<w)-1
    n = vl//w
    def lane(reg,i):
        check(0<=i<n,"sample read")
        return bank[reg%4]>>(i*w)&mask
    def pred(i):
        return p>>(i*w//8)&1
    def scalar(reg):
        return SP if reg==31 else (bank[reg%4]+reg)&vector.MASK64
    if mode=="moveP":
        low = (old & ((1<<vl)-1)) if k else 0
        bits = sum(pred(i)<<i for i in range(n))
        return (old>>vl<<vl) | ((low & ~(((1<<n)-1)<<(k*n))) | (bits<<(k*n)))
    active = [i for i in range(n) if pred(i)]
    def cell(i):
        x = lane(d,i)
        if mode=="duplicateX":
            return scalar(k)
        if mode=="duplicateQ":
            count = 128//w
            return lane(extra[0],i//count*count+k)
        if mode=="rotate":
            value = x^lane(k,i)
            r = extra[0]%w
            return (value>>r)|(value<<(w-r))
        if mode=="chooseLast":
            before,m = extra
            return x if not active else lane(m,(active[-1]+1-before)%n)
        if not pred(i):
            return x
        if mode=="copyV":
            return lane(extra[0],0)
        if mode=="copyX":
            return scalar(extra[0])
        y = lane(extra[0],i)
        if mode in ("recip","rsqrt"):
            return estimate(mode=="rsqrt",y)
        if mode=="extend":
            size,u = extra[1:]
            check(size<=w,"invalid extension width")
            return y% (1<<size) if u else vector.number(y,size)
        check(mode in ("divide","divideR"),"trial mode")
        a,b = (x,y) if mode=="divide" else (y,x)
        if not extra[1]:
            a,b = vector.number(a,w),vector.number(b,w)
        if b==0:
            return 0
        q = abs(a)//abs(b)
        return q if (a<0)==(b<0) else -q
    return (old>>vl<<vl) | sum((cell(i)&mask)<<(w*i) for i in range(n))


def records(rows):
    inputs,expected = bytearray(),bytearray()
    labels = []
    for index,row in enumerate(rows):
        mode = row["source"]
        domain = row["domain"]
        seen = set()
        for vl in domain["VL"]:
            for w in domain["esize"]:
                if domain.get("s_esize",[0])[0]>w:
                    continue
                for j in range(16):
                    params = args(row,vl,w,j)
                    fields = [index,params[1],w,(index+j)%16]+params+[0]*(8-len(params))
                    header = struct.pack("<12q",*fields)
                    raw = shake_256(header+bytes([j])).digest(1056)
                    bank = [int.from_bytes(raw[i:i+256],"little") for i in range(0,1024,256)]
                    p = int.from_bytes(raw[1024:],"little")
                    if j<5:
                        p = [0,vector.MASK256,1,1<<((vl-w)//8),vector.MASK256//3][j]
                    if mode in ("divide","divideR") and 4<=j<8:
                        d,m = params[1]%4,params[4]%4
                        if mode=="divideR":
                            d,m = m,d
                        p = vector.MASK256
                        if j==4:
                            bank[d] = sum(1<<(w*i+w-1) for i in range(2048//w))
                            bank[m] = (1<<2048)-1
                        else:
                            bank[m] = 0
                    if mode in ("rsqrt","recip") and vl==2048 and j>=8:
                        p = vector.MASK256
                        top = [(j-8)*64+i for i in range(64)]
                        seen.update(top)
                        bank[params[4]%4] = sum(x<<(32*i+23) for i,x in enumerate(top))
                    inputs.extend(header)
                    for x in bank:
                        inputs.extend(x.to_bytes(256,"little"))
                    inputs.extend(p.to_bytes(32,"little"))
                    expected.extend(transfer(mode,params,bank,p).to_bytes(256,"little"))
                    labels.append((row["target"],params,j))
        if mode in ("rsqrt","recip"):
            check(seen==set(range(512)),"estimate prefixes")
    return bytes(inputs),bytes(expected),labels


def harness(model,rows):
    # Reuse the full vector-state observer and trap handler.
    gprs = ["zR"+str(i) for i in range(31)]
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
        argv = []
        for j,(_,_,_,carrier) in enumerate(params):
            check(carrier in ("bool","int64_t","sail_int"),"specialised ABI")
            argv.append(f"nums[{j}]" if carrier=="sail_int" else f"a[{j}]")
        calls.append(f"case {i}: return {name}("+",".join(argv)+");")
        width = max(r["domain"]["esize"])
        fields = args(r,128,width,0)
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
                                  "sp=zSP_EL0=UINT64_C("+hex(SP)+");",
                                  vector.BODY,model[start:end].decode(),traps]).encode()
