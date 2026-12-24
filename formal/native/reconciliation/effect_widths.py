"""Independent producer checks on explicit fixed-width conversion arguments."""
from collections import Counter,defaultdict
import json
import re

import effect_graph as graph
import effect_runtime as runtime
import effect_values as values
import operand_proofs as proof
from open_operands import check,dims
from dispatch_formals import encode


# Local contracts on register accessors and fixed-result primitives.
CONTRACTS = {
    1:"PredicateElement IsZeroBit",
    4:"_get_GMID_EL1_Type_BS _get_DCZID_EL0_Type_BS",
    8:"Sbox",
    16:"BFMulAdd_ZA BFMaxNum BFMinNum FPConvertBF__1 BFMax BFMin BFMulAdd "
       "BFMul BFAdd_ZA BFAdd BFSub_ZA BFSub",
    32:"BFMulAddH_ZA FPMulAddH_ZA FPMulAddH BFDotAdd BFMulAddH FPDotAdd_ZA BFMulH "
       "UnsignedRecipEstimate UnsignedRSqrtEstimate FPDotAdd FPAdd_BF16 "
       "R_read S_read Rmode_read PC_read__1 PCStoreValue Poly32Mod2 LR_read",
    64:"D_read Din_read PC_read SP_read AuthDA AuthDB AuthIA AuthIB AddPACDA AddPACDB "
       "AddPACGA AddPACIA AddPACIB Strip AArch64_AddressWithAllocationTag "
       "AArch64_ChkFeat GetCurrentGCSPointer",
}
RETURNS = {encode(k):w for w,names in CONTRACTS.items() for k in names.split()}
FIELDS = {"zPSTATE.zGE":4,"zPSTATE.zIT":8,"zSCR.zbits":32,"zSPSR_mon.zbits":32,
          "zSPSR_fiq.zbits":64,"zSPSR_irq.zbits":64,"zSPSR_abt.zbits":64,
          "zSPSR_und.zbits":64,"zRGSR_EL1.zbits":64,"zFPSR.zbits":64}
EXPLICIT = ("CONVERT_OF:lbits:fbits","CONVERT_OF:sbits:fbits")


class Width:
    def __init__(self,s,sig):
        types = defaultdict(set)
        for key,n in runtime.WIDTH.findall(s):
            types[encode(key)].add(int(n))
        for _,key,ty,_ in sig["parameters"]:
            if m:=re.fullmatch(r"bits\((\d+)\)",ty):
                types[key].add(int(m[1]))
        self.types = {k:next(iter(v)) for k,v in types.items() if len(v)==1}
        self.env = {n:("literal",v[0],str(v[0])) for key,n,_,_ in sig["parameters"]
                    if len(v:=sig["finite"].get(key,[]))==1}
        self.casts = []

    def resolve(self,e):
        op,*xs = e
        if op=="lit":
            return ("literal",int(xs[0],0),xs[0])
        if op=="var":
            k = xs[0]
            if k in self.types:
                return ("known",self.types[k],"sail "+k)
            if k in FIELDS:
                return ("known",FIELDS[k],"field "+k)
            if k.endswith(".ztup0") and k[:-6] in self.env:
                return ("first",self.env[k[:-6]])
            if k.endswith(".zbits") and k[:-6] in self.env:
                return ("member",self.env[k[:-6]])
            return self.env.get(k,("variable",k))
        if op=="call":
            return self.produce(xs[0],xs[1])
        return (op,*map(self.resolve,xs))

    def produce(self,k,args):
        if k in RETURNS:
            return ("known",RETURNS[k],"result "+k)
        if k.startswith(("COPY:","CONVERT_OF:")) or k in ("INT64_C","UINT64_C","z__id"):
            return self.resolve(args[0])
        return (k,*map(self.resolve,args))

    def visit(self,block):
        for x in graph.walk(block):
            if x[0]=="assign":
                self.env[x[1]] = self.resolve(x[2])
            if x[0]=="call":
                _,k,args = x
                raw = args[1:] if args and args[0][0]=="ref" else args
                if k in EXPLICIT:
                    v,w,order = raw
                    check(order==("var","true") and w[:2]==("call","UINT64_C"),"cast ABI")
                    self.casts.append((k,v,self.resolve(v),int(w[2][0][1],0)))
                if raw is not args and not k.startswith(("RECREATE:","KILL:","CREATE:")):
                    self.env[args[0][1]] = self.produce(k,raw)
        return self.casts


def number(t):
    op,*xs = t
    if op=="literal":
        return xs[0]
    if op in ("+","-","add_int","sub_int","mult_int","*"):
        a,b = map(number,xs)
        if None not in (a,b):
            if op in ("+","add_int"): return a+b
            if op in ("-","sub_int"): return a-b
            return a*b
    return None


def width(t):
    op,*xs = t
    if op=="known":
        return xs[0]
    if op=="member" and xs[0][0] in ("zSPSR_svc_read","zSPSR_hyp_read","zFPSCR_read__1"):
        return 32
    if op=="first" and xs[0][0]=="zFPToFixedJS":
        return 32
    if op in ("zFPRoundInt","zFPMul","zFPMulAdd","zFPNeg"):
        return width(xs[0])
    if op in ("zSPSR_read","zFPToFixed","zFixedToFP","zFPConvert__1"):
        return number(xs[-1])
    if op=="literal":
        if xs[1].startswith("0b"): return len(xs[1])-2
        if xs[1].startswith("0x"): return 4*(len(xs[1])-2)
        if xs[1]=="0": return 0
    if op=="&":
        if xs[0][0]=="safe_rshift" and xs[0][1]==("variable","UINT64_MAX"):
            return 64-number(xs[0][2])
        if xs[1][0]=="literal":
            bits = xs[1][1]
            check(bits & (bits+1)==0,"noncontiguous mask")
            return bits.bit_length()
    if op=="|" and xs[0][0]=="<<":
        left = width(xs[0][1])
        if left is not None:
            return left+number(xs[0][2])
    if op in ("&","|","wireXor"):
        return width(xs[0]) or width(xs[1])
    if op in ("zROL","zROR","add_bits_int","sub_bits_int","update_fbits","zBitReverse"):
        return width(xs[0])
    if op in ("vector_subrange_lbits","zinteger_subrange"):
        if xs[1][0]=="+" and xs[1][1]==xs[2] and number(xs[1][2]) is not None:
            return number(xs[1][2])+1
        hi,lo = map(number,xs[1:])
        if None not in (hi,lo):
            return hi-lo+1
    if op in ("zElem_read","zX_read","zero_extend","sign_extend","zSignedSat","zUnsignedSat"):
        return number(xs[-1])
    if op=="zExtend":
        return number(xs[1])
    if op in ("zMem_read","zMemU_unpriv_read","zMemU_read","zMemA_read","zMemO_read",
               "zAArch64_MemSingle_read"):
        return 8*number(xs[1]) if number(xs[1]) is not None else None
    return None


REPORT = "43f846a2ab0ef572ab74ee77d3fcd72595621af08a93f35d3b18f7151321088b"
IMPORTS = "import EffectWidthRows\nopen NiuePay.EffectWidths"
NEGATIVE = ["fits (8,64) = true","fits (64,8) = true","fits (65,65) = true",
            "fits (16,32) = true","fits (0,1) = true"]


def asserted(program,node):
    check(node[0]=="zElem_read" and node[-1]==("variable","zesizze"),"unsupported width")
    branch, = [x for x in graph.walk(program)
               if x[0]=="branch" and x[1]==("arg",3)]
    no = branch[3]
    check(no[0][2:]==("assert",(("==",("arg",2),32),)),"missing integer lane assertion")
    check(no[1][2]==no[2][2]=="zD_read" and no[3][2] in
          ("zUnsignedRecipEstimate","zUnsignedRSqrtEstimate") and
          no[3][3]==(("Elem_read",("reply",no[2][1]),("index",1),("arg",2)),),
          "integer lane use")
    return 32


def freeze(x):
    return tuple(map(freeze,x)) if type(x)==list else x


def lean(table):
    lines = ["""import EffectRuntime
namespace NiuePay.EffectWidths
open EffectRuntime
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000

def fits (r : Nat × Nat) := decide (r.1 = r.2 ∧ r.2 ≤ 64)
"""]
    groups = []
    for i in range(0,len(table),64):
        name = f"pairs{i}"
        groups.append(name)
        lines.append(f"def {name} : List (Nat × Nat) := ["+
                     ",".join(f"({w},{n})" for w,n in table[i:i+64])+"]")
        lines.append(f"theorem {name}_ok : {name}.all fits = true := by decide +kernel")
    lines.append("def batches := ["+",".join(groups)+"]")
    lines.append("theorem widths : batches.all (·.all fits) = true := by")
    lines.append("  simp only [batches,List.all_cons,List.all_nil,Bool.and_true,\n    "+
                 ",".join(g+"_ok" for g in groups)+"]")
    lines.append("""theorem convert (w n : Nat) (member : (w,n) ∈ batches.flatten) (x : BitVec w) :
    (x.setWidth 64).toNat = x.toNat ∧ ((x.setWidth 64).setWidth n).toNat = x.toNat := by
  obtain ⟨rs,h,m⟩ := List.mem_flatten.mp member
  have ab : w = n ∧ n ≤ 64 := of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp widths _ h) _ m)
  obtain ⟨rfl,hw⟩ := ab
  exact ⟨(pack w hw x).1,by rw [(pack w hw x).2]⟩

#print axioms widths
#print axioms convert
end NiuePay.EffectWidths
""")
    return "\n".join(lines)


def main():
    a = graph.iv.options(__doc__,["packet","arm","inner","values","runtime"])
    _,val = dims.pinned(a.values,values.REPORT)
    _,run = dims.pinned(a.runtime,runtime.REPORT)
    sigs,_,texts,bodies = graph.inputs(a)
    programs = json.loads(val["targets.json"])
    traces = {}
    table = []
    count = Counter()
    for k in sorted(programs):
        body = bodies[k]
        syntax = graph.syntax.body(body,True)
        casts = Width(texts[k],sigs[k]).visit(syntax)
        check(len(casts)==len(re.findall(r"CONVERT_OF\((lbits|sbits), fbits\)",body)),
              "explicit conversion count "+k)
        if not casts:
            continue
        records = []
        for op,v,node,n in casts:
            w = width(node)
            if w is None:
                check(k in ("zexecute_aarch32_instrs_VRECPE_Op_A_txt",
                            "zexecute_aarch32_instrs_VRSQRTE_Op_A_txt") and
                      sigs[k]["parameters"][2][:2]==["esize","zesizze"],"unknown "+k)
                w = asserted(freeze(programs[k]),node)
                count["guarded"] += 1
            count[node[0]] += 1
            check(w==n and 0<=w<=64,"different conversion width "+k)
            records.append((len(table),op,v,node,w,n))
            table.append((w,n))
        traces[k] = records
    check(len(table)==4582 and count["guarded"]==2,"explicit conversion coverage")
    report = dict(values=values.REPORT,runtime=runtime.REPORT,targets=len(traces),
                  conversions=len(table),producers=count)
    tables = dict(records=traces,contracts=RETURNS,fields=FIELDS)
    files = dict(EffectProgram=val["EffectProgram.lean"].decode(),
                 EffectRuntime=run["EffectRuntime.lean"].decode(),EffectWidthRows=lean(table))
    print(len(traces),len(table),"fixed-width sites",flush=True)
    proof.seal(a,REPORT,files,tables,report,IMPORTS,NEGATIVE)


if __name__=="__main__":
    main()
