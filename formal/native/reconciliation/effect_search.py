"""Reconstruct the unique predicate search in both PNEXT execution bodies."""
import argparse
from hashlib import shake_256
import json
from pathlib import Path
import struct
import re

import effect_dataflow as data
import effect_graph as graph
import effect_predicate_trials as trials
import effect_value_rows as encoding
import operand_proofs as proof
from open_operands import abi, base, check, dims, read

REPORT = "0cdb11996f7b868f28b908a696e26f6cf0d1d717c57b0c75fb158d2b7672de18"
TARGET = "zexecute_PNEXT_P_P_P__"
DECODER = "zdecode_PNEXT_P_P_P__"
READS = set("zCheckSVEEnabled zP_read zLastActiveElement zActivePredicateElement zPredTest zP_set".split())
FLAGS = {"zPSTATE.z"+k for k in "NZCV"}
IMPORTS = "import EffectSearch\nopen NiuePay.EffectSearch"
FALSE = [
    "exampleRun 0 4 0 = (.normal,0,[0,1,2,3])",
    "exampleRun 3 3 3 = (.normal,3,[3])",
    "exampleRun 5 3 4 = (.normal,3,[])",
    "exampleRun (-2) 4 0 = (.normal,0,[0])",
    "exampleRun 2 5 5 = (.normal,5,[2,3,4,5])",
    "exercise 3 257 65537 = (.normal,[1,2],256,0)",
    "exercise 5 0 65537 = (.normal,[1,2,3],65536,0)",
]

SAIL_LOOP = """next : int = LastActiveElement(operand, esize) + 1;
    while next < elements & not_bool(ActivePredicateElement(mask, next, esize)) do {
        next = next + 1
    };
    let 'next = next;"""

C_LOOP = """while_96365: ; {
    bool zgaz3271985;
    {
        RECREATE(sail_int)(&zghz3160129);
        CONVERT_OF(sail_int, mach_int)(&zghz3160129, zelements);
        zgaz3271985 = lt(zghz3160114, zghz3160129);
    }
    bool zgsz3167198;
    if (zgaz3271985) {
        bool zgaz3271984;
        {
            RECREATE(sail_int)(&zghz3160128);
            CONVERT_OF(sail_int, mach_int)(&zghz3160128, zesizze);
            zgaz3271984 = zActivePredicateElement(zghz3160112, zghz3160114, zghz3160128);
        }
        zgsz3167198 = not(zgaz3271984);
    } else { zgsz3167198 = false; }
    zgsz3167199 = zgsz3167198;
    if (!(zgsz3167199)) goto wend_96366;
    {
        RECREATE(sail_int)(&zghz3160127);
        CONVERT_OF(sail_int, mach_int)(&zghz3160127, INT64_C(1));
        add_int(&zghz3160114, zghz3160114, zghz3160127);
    }
    zgsz3167200 = UNIT;
    goto while_96365;
} wend_96366: ;"""

SYMBOLS = [
    ("operation","+",2), ("reply",3), ("constant",1), ("operation","-",2),
    ("operation","DIV",2), ("arg",0), ("arg",2), ("operation","==",2),
    ("carry",0,0), ("index",0), ("reply",1), ("operation","not",1),
    ("reply",4), ("constant","false"), ("arg",1), ("constant",8),
    ("operation","<",2), ("exit",0,0), ("operation","Elem_set",4),
    ("operation","Zeros",1), ("operation","ZeroExtend",2), ("operation","slice",3),
    ("reply",5), ("constant",0), ("constant",2), ("constant",3), ("reply",2), ("arg",3)
]
ACTIONS = [
    ("call",4,"zActivePredicateElement"), ("call",6,"zP_set"),
    *(("write","zPSTATE.z"+k) for k in "VCZN"),
    ("call",5,"zPredTest"), ("call",3,"zLastActiveElement"), ("call",2,"zP_read"),
    ("call",1,"zP_read"), ("call",0,"zCheckSVEEnabled")
]


def space(x):
    return " ".join(x.split())


def project(sig,text,c):
    # The short-circuit test and the back edge are checked separately from
    # the symbolic substitution. An extra destination or fallthrough fails.
    check(space(text).count(space(C_LOOP if c else SAIL_LOOP))==1,"unexpected search")
    block = graph.syntax.body(text,c)
    if c:
        labels = [k for k,x in enumerate(block) if x[0]=="label" and x[1].startswith("while_")]
        check(labels==[60] and block[74]==("label","wend_96366"),"loop location")
        check(block[3]==("if",("var","have_exception"),(("goto","end_block_exception_96370"),),())
              and block[-2:]==(("label","end_block_exception_96370"),("return",("var","UNIT"))),
              "access trap")
        check(sum(x[0]=="goto" and not x[1].startswith("finish_match_")
                  for x in graph.walk(block))==3,"other transfers")
    else:
        check([i for i,x in enumerate(block) if x[0]=="while"]==[8],"other search")
    reader = (data.C if c else data.Sail)(sig,READS,FLAGS)
    reader.block(block)
    return data.normalize(reader.out)


def bind(program,source):
    # Number the isolated loop first, so the proof is independent of the
    # traversal order in the full instruction inventory.
    r = encoding.Rows()
    check(program[4][0]=="loop","missing search")
    loop = r.step(program[4])
    full = r.block(program)
    check(list(r.symbols)==SYMBOLS and list(r.actions)==ACTIONS,"primitive assignment")
    check(r.lines==re.findall(r"^def e\d+ : Expr := .*$",source,re.M),"expression table")
    def stmt(name):
        return space(source.split("def "+name+" : Stmt :=",1)[1].split("\n\n",1)[0])
    check(loop==stmt("emitted"),"wrong loop")
    check(full==stmt("pnext").replace("emitted",loop).replace("suffixStmt",stmt("suffixStmt")),
          "body differs from theorem")


def mutations(sig,s,c,lean):
    changes = [
        (False,"while next < elements","while next <= elements"),
        (False,"next + 1","next + 2"),
        (False,"ActivePredicateElement(mask","ActivePredicateElement(operand"),
        (False,"PredTest(mask","PredTest(operand"),
        (False,"P_read(v, PL)","P_read(dn, PL)"),
        (False,"P_set(dn, PL)","P_set(v, PL)"),
        (True,"lt(zghz3160114,","lteq(zghz3160114,"),
        (True,"zgsz3167198 = false","zgsz3167198 = true"),
        (True,"zActivePredicateElement(zghz3160112","zActivePredicateElement(zghz3160113"),
        (True,"goto while_96365","goto wend_96366"),
        (True,"if (have_exception)","if (false)"),
        (True,"zsplit_vec >> INT64_C(3)","zsplit_vec >> INT64_C(2)"),
        (True,"UINT64_C(0b1)","UINT64_C(0b0)"),
    ]
    for generated,a,b in changes:
        text = c if generated else s
        check(text.count(a)==1,"mutation site "+a)
        try:
            bind(project(sig,text.replace(a,b),generated),lean)
        except ValueError:
            continue
        raise ValueError("accepted edit "+a)
    return changes


def records(domain):
    """One packed register case for every legal argument vector."""
    inputs,expected = bytearray(),bytearray()
    outcomes = dict(first=0,middle=0,last=0,absent=0,alias=0)
    for vl in domain["VL"]:
        low = (1 << (vl//8))-1
        for width in domain["esize"]:
            positions = range(0,vl//8,width//8)
            for dn in domain["dn"]:
                for v in domain["v"]:
                    header = struct.pack("<12q",0,dn,width,v^dn,vl,dn,width,v,0,0,0,0)
                    # The common predicate driver initializes four 256-bit bank
                    # patterns, indexed by register number modulo four.
                    raw = shake_256(header).digest(1152)
                    p = [int.from_bytes(raw[i:i+32],"little") for i in range(1024,1152,32)]
                    x = (dn*7+v)%8
                    if x<6:
                        p[dn%4] &= ~low
                        if x==1:
                            p[dn%4] |= 1
                        if x==2:
                            p[dn%4] |= 1<<positions[-1]
                        if x==3:
                            p[v%4] = 0
                        if x==4:
                            p[v%4] = 1<<positions[-1]
                        if x==5:
                            p[v%4] = low
                    inputs.extend(header+raw[:1024]+b"".join(z.to_bytes(32,"little") for z in p))
                    prev = max((i for i in positions if (p[dn%4]>>i)&1),default=-1)
                    active = [i for i in positions if (p[v%4]>>i)&1]
                    i = next((i for i in active if i>prev),None)
                    if i is None:
                        bits,nzcv = 0,6
                        outcomes["absent"] += 1
                    else:
                        bits = 1<<i
                        nzcv = (8 if i==active[0] else 0) | (2 if i!=active[-1] else 0)
                        outcomes["first" if i==active[0] else "last" if i==active[-1] else "middle"] += 1
                    outcomes["alias"] += int(v==dn)
                    expected.extend(((p[dn%4]&~low)|bits).to_bytes(32,"little"))
                    expected.extend(nzcv.to_bytes(8,"little"))
    check(len(expected)==5120*40 and min(outcomes.values())>0,"coverage")
    return bytes(inputs),bytes(expected),outcomes


def native(a,sig,info):
    model = read(a.arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",512<<20,abi.dec.MODEL)
    names = {"dn":"d","v":"g"}
    # Map only the labels used to choose disabled-mode input constants.
    # Generated parameter order and carrier types are checked by the driver.
    row = dict(target=TARGET,domain={names.get(k,k):v for k,v in sig["finite"].items()},
               parameters=[[names.get(k,k),*tail] for k,*tail in sig["parameters"]])
    driver = trials.harness(model,[row])
    inputs,expected,outcomes = records(sig["finite"])
    runtime = base.values.runtime(a.packet)
    if a.archive:
        observed = read(a.archive/"observed.bin",1<<20)
        binary = json.loads(read(a.archive/"report.json",1<<20,REPORT))["executable"]
    else:
        check(a.object and a.gmp,"supply the fixed --object and --gmp")
        observed,binary = trials.setup.native.run(a.packet,a.object,a.gmp.resolve(),a.clang.resolve(),
                                                  driver,inputs)
    def verify(output):
        ref,trap = output[:336],output[336:672]
        check(ref==trap and struct.unpack("<QQ",trap[:16])==(1,0x66000000),"disabled exception")
        check(output[672:]==expected,"predicate result")
    verify(observed)
    offsets = [336,672,703,704,len(observed)-1]
    for pos in offsets:
        try:
            verify(observed[:pos]+bytes([observed[pos]^1])+observed[pos+1:])
        except ValueError:
            continue
        raise ValueError("accepted trial edit")
    info.update(native=5120,disabled=1,outcomes=outcomes,inputs=proof.digest(inputs),
                object=trials.setup.native.OBJECT,runtime=runtime,executable=binary,edits=offsets)
    return {"observed.bin":observed,"driver.c":driver}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("packet","arm","inner","object","gmp","lean-bin"):
        parser.add_argument("--"+key,type=Path,required=key in ("packet","arm","inner"))
    parser.add_argument("--clang",type=Path,default=Path("/usr/bin/clang"))
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--out",type=Path)
    group.add_argument("--archive",type=Path)
    a = parser.parse_args()
    check(bool(a.out)==bool(a.lean_bin),"use --lean-bin with --out")
    sigs,labels,sail,c = graph.inputs(a)
    sve = [k for k,v in sigs.items() if v["file"]=="src/instrs64_sve.sail"]
    check([k for k in sve if re.search(r"\bwhile\b",sail[k])]==[TARGET],
          "other Sail execution loop")
    check([k for k in sve if re.search(r"\bwhile_\d+:",c[k])]==[TARGET],
          "other generated execution loop")
    sig = sigs[TARGET]
    vl = [128,256,512,1024,2048]
    check(sig["finite"]==dict(VL=vl,dn=list(range(16)),esize=[8,16,32,64],v=list(range(16))) and
          [x[:2] for x in sig["parameters"]]==[["VL","zVL"],["dn","zdn"],["esize","zesizze"],
                                                ["v","zv"]],"domain")
    selected = [(i,r) for i,r in enumerate(labels) if r[2]==TARGET]
    _,doc = dims.pinned(a.arm/"compiler/execution-formals",abi.REPORT)
    calls = json.loads(doc["sites.json"])[DECODER]["calls"]
    for j,((offset,label),args,length) in enumerate(zip(selected,calls,vl,strict=True)):
        check(offset==4749+j and label==[DECODER,j,TARGET],"call label")
        check(args==[[str(length),"dn","esize","v"],[f"INT64_C({length})","zdn","zesizze","zv"],
                     ["literal","name","name","name"]],"argument order")
    s,c = sail[TARGET],c[TARGET]
    files = {k:(proof.HERE/(k+".lean")).read_text() for k in ("EffectProgram","EffectSearch")}
    src,dst = project(sig,s,False),project(sig,c,True)
    check(src==dst,"unmatched bodies")
    bind(src,files["EffectSearch"])
    edits = mutations(sig,s,c,files["EffectSearch"])
    info = dict(target=TARGET,model=abi.dec.MODEL,join=graph.join.REPORT,signatures=abi.REPORT,
                sail=proof.digest(s.encode()),c=proof.digest(c.encode()),sites=len(calls),
                arguments=sum(len(x[1]) for x in calls),expressions=37,changes=len(edits))
    tables = dict(sail=src,generated=dst,labels=selected,arguments=calls,symbols=SYMBOLS,
                  actions=ACTIONS,mutations=edits)
    tables.update(targets=[TARGET])
    blobs = native(a,sig,info)
    print("Packed trials",info["outcomes"],flush=True)
    proof.seal(a,REPORT,files,tables,info,IMPORTS,FALSE,blobs)


if __name__=="__main__":
    main()
