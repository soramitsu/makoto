#!/usr/bin/env python3
"""Bind helper reply proofs to individual execution argument histories."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import dispatch_audit
import execution_replies_masks as masks
import execution_replies_paths as paths
import execution_writes as writes
from operand_proofs import scalar_scan

abi,dims,check,read = writes.abi,writes.dims,writes.check,writes.read
HERE = Path(__file__).resolve().parent
REPORT = "ccea863f5d68f36d7aadd9aee1c6f0d02e6d2877017f2dfe1be690a03a140d47"


def inputs(packet,arm):
    tree = packet/"inputs/new/arm-v9.4-a"
    files = {k:read(tree/k,12<<20,h).decode()
             for k,h in abi.source.pin.arm(tree,"new")[0]["inputs"]}
    text = "\n".join(files.values())
    model = read(arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",512<<20,abi.dec.MODEL)
    spans = abi.census.index(model)
    source,c = {},{}
    for k in (*paths.BOTH,"DecodeBitMasks"):
        program = files["src/stubs.sail" if k=="ConstrainUnpredictable" else "src/v8_base.sail"]
        source[k], = re.findall(r"^function "+k+r" [^=\n]+ = \{.*?^}",program,re.M|re.S)
    keys = sorted(set(source) | set(paths.EXTRA) | set(masks.EXTRA) | {"HighestSetBit"})
    for k in keys:
        c[k] = model[spans["z"+k]].decode()
    enums = {}
    for k in ("Constraint","SRType","FPRounding"):
        raw, = re.findall(r"^enum "+k+r" = \{([^}]+)\}",files["src/v8_base.sail"],re.M)
        tags = enums[k] = [n.strip() for n in raw.split(",")]
        decl = "enum z"+k+" { "+", ".join(map(abi.encode,tags))+" };"
        check(model.count(decl.encode())==1 and len(set(tags))==len(tags),"enum mismatch")
    check(enums["Constraint"][0]=="Constraint_NONE","wrong default")
    fpcr, = re.findall(r"^bitfield FPCRType : bits\(64\) =\s+\{([^}]+)\}",text,re.M)
    check("RMode : 23..22," in fpcr,"mode bit range")
    for fragment in (
        "val DecodeImmShift : (bits(2), bits(5)) -> (SRType, int)",
        "function __UNKNOWN_Constraint () = undefined",
        "function Bit(b) = b[0]",
        "function Ones(n) = sail_ones(n)",
        "function Zeros(n) = sail_zeros(n)",
        "overload Slice = {slice, Slice_int}",
        "function integer_subrange(i, hi, lo) = get_slice_int(hi - lo + 1, i, lo)",
        """function ROR (x, shift) = {
    if shift == 0 then x else
      let 'm = MOD(shift, 'N) in LSR(x, m) | LSL(x, 'N - m)
}""",
        """function HighestSetBit x = {
    foreach (i from ('N - 1) to 0 by 1 in dec) {
        if [x[i]] == 0b1 then {
            return(i)
        };
        ()
    };
    return(negate(1))
}"""):
        check(fragment in text,"primitive source "+fragment.splitlines()[0])
    abi.census.correspond(scalar_scan(True).encode(),c["HighestSetBit"].encode())
    return source,c,enums


def width(expr):
    op,*args = expr
    if op=="field":
        check(0<=args[0] and args[1]>0 and sum(args)<=32,"bad field")
        return args[1]
    if op=="bits":
        check(0<=args[1]<2**args[0],"bit literal")
        return args[0]
    if op=="slice":
        lo,w,x = args
        check(lo>=0 and w>0 and lo+w<=width(x),"wrong slice")
        return w
    check(op=="join" and args[0]==width(args[2]),"bad join")
    return args[0]+width(args[1])


def domain(key,xs,parent):
    if key in paths.REQUESTS:
        check(not xs,"constraint arguments")
        return "constraint"
    if key in ("fpcr","fpscr"):
        check(not xs and parent=="round_mode","unprojected register bits")
        return "rounding"
    if key=="round_mode":
        check(xs in ([["reply","fpcr"]],[["reply","fpscr"]]),"mode register")
        return "rounding"
    if key=="rounding":
        check(len(xs)==1 and width(xs[0])==2,"rounding width")
        return "rounding"
    if key in ("first_shift_tuple","second_shift_tuple"):
        check(list(map(width,xs))==[2,5],"shift input widths")
        return "shift"
    if key in ("half","one","two"):
        sign,w = xs
        check(width(sign)==1 and w==["shl",["num",8],["field",22,2]],"FP constant domain")
        return "constant"
    if key=="vfp_imm":
        val,w = xs
        check(width(val)==8 and w[0]=="num" and w[1] in (16,32,64),"VFP domain")
        return "vfp"
    check(key in ("first_bitmasks","second_bitmasks"),"unhandled reply "+key)
    n,s,r,imm,w = xs
    check([width(n),width(s),width(r)]==[1,6,6] and imm in (["num",0],["num",1])
          and (w==["num",64] or (w[0]=="if" and w[2:]==[["num",32],["num",64]])),
          "mask input widths")
    return "bitmasks"


def roles(expr,parent=None):
    if isinstance(expr,list):
        if expr and expr[0]=="reply":
            key = expr[1]
            yield domain(key,expr[2:],parent)
            parent = key
        for x in expr:
            yield from roles(x,parent)


def positions(parent):
    traces,bindings = [json.loads(parent[k+".json"]) for k in ("traces","bindings")]
    out = []
    skipped = {"first_a32_carry","second_a32_carry","first_t32_carry","second_t32_carry"}
    contracts = writes.proof.contracts(traces)
    for k,i,j,x,y,index,needs,_ in bindings:
        trace = traces[index]
        keys = contracts[index]
        check(keys+(["ConditionPassed"] if trace[0] else [])==needs,"changed replies")
        if not keys or skipped.intersection(keys):
            continue
        family, = set(roles(trace))
        out.append([k,i,j,index,family,keys])
    check(Counter(r[4] for r in out)==dict(shift=107,constraint=276,constant=40,rounding=93,
          vfp=4,bitmasks=30) and len({tuple(r[:3]) for r in out})==550,"reply domain")
    return out


def freeze(x):
    return tuple(map(freeze,x)) if isinstance(x,list) else x


def controls(source,c):
    tests = []
    def changed(name,raw,key,before,after,run):
        check(before in raw[key],"absent control "+name)
        if key!='DecodeBitMasks':
            keys = paths.BOTH if raw is source else paths.BOTH+paths.EXTRA
            raw = {k:raw[k] for k in keys}
        check(run(raw),"control baseline "+name)
        mutant = {**raw,key:raw[key].replace(before,after,1)}
        try:
            result = run(mutant)
        except ValueError:
            result = False
        check(result is False,"accepted control "+name)
        tests.append(name)
    def rotation(raw):
        r = masks.load(raw,False).masks(0,3,paths.hp.const(31,6),True,64)
        return r==masks.compressed(0,3,31,True,64)
    def shift(raw,ty,amount,answer):
        machine = paths.machine(raw,True)
        return machine.invoke("DecodeImmShift",paths.hp.const(ty,64),paths.hp.const(amount,64))==answer
    changed("RRX tag",c,"DecodeImmShift","zSRType_RRX","zSRType_ROR",
            lambda raw:shift(raw,3,0,("SRType_RRX",1)))
    changed("zero shift",c,"DecodeImmShift","INT64_C(32)","INT64_C(31)",
            lambda raw:shift(raw,1,0,("SRType_LSR",32)))
    changed("rounding order",c,"FPDecodeRounding","zFPRounding_POSINF","zFPRounding_NEGINF",
            lambda raw:paths.machine(raw,True).invoke("FPDecodeRounding",paths.hp.const(1,64))
            =="FPRounding_POSINF")
    changed("constraint choice",c,"undefined_Constraint","zConstraint_NONE","zConstraint_UNKNOWN",
            lambda raw:paths.machine(raw,True).invoke("ConstrainUnpredictable",paths.REQUESTS[0])
            =="Constraint_NONE")
    changed("one exponent",source,"FPOne","Ones(E - 1)","Zeros(E - 1)",
            lambda raw:paths.hp.unsigned(paths.machine(raw,False).invoke("FPOne",(0,),32))
            ==0x3f800000)
    changed("VFP sign",source,"VFPExpandImm","[imm8[7]]","[imm8[6]]",
            lambda raw:paths.hp.unsigned(paths.machine(raw,False).invoke(
                "VFPExpandImm",paths.hp.const(128,8),32))>>31==1)
    changed("lost rotation",source,"DecodeBitMasks","ROR(welem, r)","ROR(welem, 0)",rotation)
    changed("lost exception",c,"DecodeBitMasks","have_exception = true","have_exception = false",
            lambda raw:bool(masks.load(raw,True)))
    return tests


def proof(tables,records,choices):
    def array(xs):
        chunks = ["["+", ".join(xs[i:i+48])+"]" for i in range(0,len(xs),48)]
        return " ++\n    ".join(chunks)
    def bank(data):
        shifts = array([f"({t}, {n})" for t,n in data["shifts"]])
        replies = array([f'("{k}",{n})' for k,n in
                         zip(paths.REQUESTS,data["constraints"],strict=True)])
        values = [array(list(map(str,data[k]))) for k in ("constants","rounding","vfp")]
        return "⟨"+",\n   ".join([shifts,replies,*values])+"⟩"
    sites = array(["t"+str(r[3]) for r in records])
    return f"""import ExecutionReplies
import ExecutionWritesRows
namespace NiuePay.ExecutionReplies
open ExecutionWrites
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def fromSail : Bank := {bank(tables[0])}
def fromC : Bank := {bank(tables[1])}

theorem same : fromC = fromSail := by rfl

theorem chosen : ∃ pick : Fin {choices}, fromC.constraints.all (fun p => p.2 == pick.val) = true := by
  exact ⟨⟨0,by decide⟩,by decide⟩

theorem lengths : fromC.shifts.length = 128 ∧ fromC.rounding.length = 4 ∧
    fromC.constants.length = 18 ∧ fromC.constraints.length = 5 ∧
    fromC.vfp.length = 768 := by decide

def sites : List Trace := {sites}

theorem count : sites.length = 550 := by rfl

theorem resolved (i : Fin sites.length) (word : Nat) (passed : Bool) (fp : BitVec 64)
    (unused : Nat) (reached : (!(sites.get i).gated || passed) = true) :
    ∃ j v, j < (sites.get i).events.length ∧
      observe (frame fromSail word passed fp unused) false (sites.get i) = some (j,v) ∧
      observe (frame fromC word passed fp unused) true (sites.get i) = some (j,v) :=
  independent_banks fromSail fromC same word passed fp unused (sites.get i) reached

#print axioms same
#print axioms chosen
#print axioms lengths
#print axioms count
#print axioms resolved
end NiuePay.ExecutionReplies
"""


def audit(packet,arm,folder):
    parent,data = dims.pinned(folder,writes.REPORT)
    check(parent["model"]==abi.dec.MODEL and parent["runtime"]==writes.runtime(packet),
          "wrong runtime or repaired C")
    records = positions(data)
    source,c,enums = inputs(packet,arm)
    left = paths.machine({k:source[k] for k in paths.BOTH},False)
    right = paths.machine({k:c[k] for k in paths.BOTH+paths.EXTRA},True)
    tables = [paths.project(m,enums) for m in (left,right)]
    check(tables[0]==tables[1],"helper tables disagree")
    check(tables[0]["constraints"]==[0]*len(paths.REQUESTS),"wrong unspecified result")
    for choice in enums["Constraint"]:
        left.choice = choice
        for k in paths.REQUESTS:
            check(left.invoke("ConstrainUnpredictable",k[1:])==choice,"constraint domain")
    mask_report = masks.project(source,c)
    check(mask_report["cases"]==dict(pair=23360,undefined=1216,assertion=8192),
          "mask outcomes changed")
    groups = Counter(r[4] for r in records)
    report = dict(writes=writes.REPORT,model=abi.dec.MODEL,runtime=parent["runtime"],
                  groups=groups,positions=len(records),calls=len({tuple(r[:2]) for r in records}),
                  decoders=len({r[0] for r in records}),controls=controls(source,c),masks=mask_report,
                  remaining=parent["helper_values"]-len(records),
                  hashes={k:sha256(v.encode()).hexdigest() for codes,ext in
                          ((source,".sail"),(c,".c")) for k,v in ((k+ext,v) for k,v in codes.items())})
    products = dict(positions=[r[:3] for r in records],sites=records,
                    tables=dict(source=tables[0],emitted=tables[1],enums=enums))
    files = {k:data[k+".lean"].decode() for k in ("ExecutionOperands","ExecutionWrites",
                                                  "ExecutionWritesRows")}
    files["ExecutionReplies"] = (HERE/"ExecutionReplies.lean").read_text()
    files["ExecutionRepliesRows"] = proof(tables,records,len(enums["Constraint"]))
    return report,products,files


def replay(report,products,files,archive,lean,pin=REPORT):
    result = {k+".json":abi.serialize(x) for k,x in products.items()}
    result.update({k+".lean":v.encode() for k,v in files.items()})
    if archive:
        logs = json.loads(read(archive/"report.json",1<<20,pin))["logs"]
    else:
        check(lean,"supply --lean-bin for fresh proof replay")
        with TemporaryDirectory() as stage:
            logs = dispatch_audit.replay(files,Path(stage)/"proof",lean.resolve(),1)
    report.update(logs=logs,audited=dispatch_audit.verified(files,logs),
                  files={k:sha256(v).hexdigest() for k,v in result.items()})
    result["report.json"] = abi.serialize(report,pretty=True)
    return result


def publish(args,result,pin,label):
    digest = sha256(result["report.json"]).hexdigest()
    check(digest==pin,"changed proof report "+digest)
    if args.out:
        args.out.mkdir(parents=True,exist_ok=False)
        for name,body in result.items():
            (args.out/name).write_bytes(body)
    else:
        for name,body in result.items():
            check(read(args.archive/name,16<<20)==body,"changed "+name)
    print(label,digest)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    for key in ("packet","arm","root","writes"):
        cli.add_argument("--"+key,type=Path,required=True)
    cli.add_argument("--lean-bin",type=Path)
    mode = cli.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out",type=Path)
    mode.add_argument("--archive",type=Path)
    args = cli.parse_args()
    meta,products,files = audit(args.packet,args.arm,args.writes)
    open_positions = {tuple(r[:3]) for r in writes.dims.open_positions(args.arm,args.root)
                      if r[6][0]=="writes"}
    check(set(map(tuple,products["positions"]))<=open_positions,"wrong operand parent")
    result = replay(meta,products,files,args.archive,args.lean_bin)
    publish(args,result,REPORT,"Verified helper replies at 550 guarded arguments.")


if __name__=="__main__":
    main()
