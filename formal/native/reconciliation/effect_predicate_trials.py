"""Exercise predicate and flag updates in the repaired full Arm object."""
from hashlib import shake_256
import struct

import effect_predicate_reader as reader
import effect_vector_trials as vector
from open_operands import check

setup = vector.setup


def arguments(row,vl,w,j):
    c = row["domain"]
    m = 2
    n = 2 if j==6 else 1
    d = (0,3,1,15)[j%4]
    immediate = ((0,1,127,7) if "imm" in c else (0,-1,15,-16))[j%4]
    fields = dict(VL=vl,d=d,esize=w,n=n,m=m,g=3,imm=immediate,
                  is_unsigned=j%2,setflags=j%2,op=j//2)
    for k,limits in c.items():
        check(fields[k] in limits,"predicate parameter "+k)
    return [fields[x[0]] for x in row["parameters"]]


def result(mode,params,w,p,z,flags):
    vl,d = params[:2]
    n = vl//w
    ps = w//8
    top = p[d%4]>>(vl//8)<<(vl//8)
    if mode=="pFalse":
        return top,flags
    if mode=="pRev":
        return top | vector.reverse(p[params[3]%4],vl//8,ps),flags
    mask = p[params[3]%4]
    active = []
    val = top
    for i in range(n):
        def predicate(k):
            return p[params[k]%4]>>(i*ps) & 1
        def operand(k,size):
            raw = z[params[k]%4]>>(i*w//size*size) & ((1<<size)-1)
            return raw if params[7] else vector.number(raw,size)
        if mask>>(i*ps)&1:
            if mode in reader.CMP:
                a = operand(5,w)
                b = params[4] if mode=="immediate" else operand(4,64 if mode=="wide" else w)
                bit = int((a==b,a!=b,a>=b,a>b,a<b,a<=b)[params[6]])
            else:
                a,b = predicate(5),predicate(4)
                bit = {"pAnd":a&b,"pBic":a&~b,"pEor":a^b,"pNand":1^(a&b),
                       "pNor":1^(a|b),"pOrn":a|(1^b),"pOrr":a|b,"pSel":a}[mode]
            active.append(bit)
        else:
            bit = predicate(4) if mode=="pSel" else 0
        val |= bit<<(ps*i)
    if mode in reader.CMP or mode!="pSel" and params[6]:
        start = active[0] if active else 0
        end = active[-1] if active else 0
        flags = (start<<3) | ((not any(active))<<2) | ((1-end)<<1)
    return val,flags


def records(rows):
    inputs,expected = bytearray(),bytearray()
    labels = []
    for idx,r in enumerate(rows):
        for vl in r["domain"]["VL"]:
            for w in r["domain"].get("esize",[8]):
                for j in range(12):
                    args = arguments(r,vl,w,j)
                    flags = (idx+j)%16
                    fields = [idx,args[1],w,flags]+args+[0]*(8-len(args))
                    header = struct.pack("<12q",*fields)
                    inputs.extend(header)
                    payload = shake_256(header+bytes([j])).digest(1152)
                    inputs.extend(payload[:1024])
                    z = [int.from_bytes(payload[i:i+256],"little") for i in range(0,1024,256)]
                    p = [int.from_bytes(payload[i:i+32],"little") for i in range(1024,1152,32)]
                    if j<4:
                        p[3] = [0,(1<<256)-1,1,1<<(vl//8-w//8)][j]
                    for x in p:
                        inputs.extend(x.to_bytes(32,"little"))
                    outcome,nzcv = result(r["source"],args,w,p,z,flags)
                    expected.extend(outcome.to_bytes(32,"little")+nzcv.to_bytes(8,"little"))
                    labels.append((r["target"],args,j))
    check(len(labels)==7440,"predicate trial count")
    return bytes(inputs),bytes(expected),labels


BODY = r"""
    sail_int nums[8];
    for(int i=0;i<8;i++) CREATE(sail_int)(&nums[i]);
    mpz_t bank[4],pred[4];
    for(int i=0;i<4;i++){ mpz_init(bank[i]); mpz_init(pred[i]); }
    int64_t fields[12];
    uint64_t data[144];
    for(;;) {
        size_t len=fread(fields,1,sizeof fields,stdin);
        if(!len && feof(stdin)) break;
        if(len!=sizeof fields || fread(data,1,sizeof data,stdin)!=sizeof data) return 12;
        int target=fields[0],d=fields[1];
        const int64_t *a=fields+4;
        if(d<0 || d>=16 || a[0]<128 || a[0]>2048) return 13;
        for(int i=0;i<4;i++) {
            mpz_import(bank[i],32,-1,8,0,0,data+i*32);
            mpz_import(pred[i],4,-1,8,0,0,data+128+i*4);
        }
        for(int i=0;i<32;i++) mpz_set(*z_Z.data[i].bits,bank[i%4]);
        for(int i=0;i<16;i++) mpz_set(*z_P.data[i].bits,pred[i%4]);
        for(int i=0;i<8;i++) mpz_set_si(nums[i],a[i]);
        flags(fields[3]);
        struct zProcState pst=zPSTATE;
        zZCR_EL3.zbits=(a[0]/128)-1;
        if(zCurrentVL_read(UNIT)!=a[0] || have_exception) return 14;
        unit result=invoke(target,a,nums);
        if(result!=UNIT || have_exception || z_PC!=pc || zSP_EL0!=sp ||
           zCurrentVL_read(UNIT)!=a[0] || z_Z.len!=32 || z_P.len!=16) return 15;
        for(int i=0;i<31;i++) if(*gprs[i]!=101+i) return 17;
        for(int i=0;i<32;i++)
            if(z_Z.data[i].len!=2048 || mpz_cmp(*z_Z.data[i].bits,bank[i%4])) return 18;
        for(int i=0;i<16;i++)
            if(z_P.data[i].len!=256 || (i!=d && mpz_cmp(*z_P.data[i].bits,pred[i%4]))) return 19;
        if(mpz_sgn(*z_P.data[d].bits)<0 || mpz_size(*z_P.data[d].bits)>4) return 20;
        for(int j=0;j<4;j++) output(mpz_getlimbn(*z_P.data[d].bits,j));
        if(zPSTATE.zN>1 || zPSTATE.zZ>1 || zPSTATE.zC>1 || zPSTATE.zV>1) return 21;
        output((zPSTATE.zN<<3)|(zPSTATE.zZ<<2)|(zPSTATE.zC<<1)|zPSTATE.zV);
        flags(fields[3]);
        if(memcmp(&pst,&zPSTATE,sizeof pst)!=0) return 16;
    }
    for(int i=0;i<4;i++){ mpz_clear(pred[i]); mpz_clear(bank[i]); }
    for(int i=0;i<8;i++) KILL(sail_int)(&nums[i]);
    model_fini();
    return fflush(stdout)!=0;
}
"""


def harness(model,rows):
    gprs = ["zR"+str(i) for i in range(31)]
    lines = [setup.ABI,setup.native.reset.abi(model),"extern uint64_t "+", ".join(gprs)+";",
             "static uint64_t *const gprs[]={"+",".join("&"+k for k in gprs)+"};",
             "enum zSVECmp { "+", ".join("zCmp_"+k for k in reader.TAGS)+" };"]
    calls = ["static unit invoke(int target,const int64_t *a,sail_int *nums) { switch(target) {"]
    disabled = []
    for i,r in enumerate(rows):
        name,params = r["target"],r["parameters"]
        decl = "unit "+name+"("+", ".join(p[3] for p in params)+");"
        check(("\n"+decl+"\n").encode() in model,"predicate prototype "+name)
        lines.append(decl)
        args = []
        for j,(_,_,_,ty) in enumerate(params):
            check(ty in ("enum zSVECmp","sail_int","bool","int64_t"),"predicate ABI")
            args.append(f"nums[{j}]" if ty=="sail_int" else f"a[{j}]")
        calls.append(f"case {i}: return {name}("+",".join(args)+");")
        fields = arguments(r,128,8,0)
        disabled.append("case "+str(i)+": { const int64_t a[8]={"+",".join(map(str,fields))+
                        "}; sail_int nums[8]; for(int i=0;i<8;i++) { CREATE(sail_int)(&nums[i]);"
                        " mpz_set_si(nums[i],a[i]); } result=invoke(target,a,nums);"
                        " for(int i=0;i<8;i++) KILL(sail_int)(&nums[i]); break; }")
    calls.append("default: exit(41); } }")
    traps = setup.TRAPS.replace("target<64","target<"+str(len(rows))).replace(
        "DISABLED","\n".join(disabled))
    start = model.index(b"\nenum kind_zexception {")
    end = model.index(b"\nstatic void CREATE(zexception)",start)
    return "\n".join(lines+calls+[setup.PRE.split("    sail_int es,number;")[0],
                                  BODY,model[start:end].decode(),traps]).encode()

