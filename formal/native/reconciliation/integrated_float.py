"""Qualify the 56 static calls to A64 scalar floating/integer conversion."""
import argparse
from collections import Counter
from dataclasses import replace
import itertools
import json
from pathlib import Path
import re
import struct
import subprocess
from tempfile import TemporaryDirectory

import dispatch_c
import dispatch_audit as audit
import effect_graph
import integrated_policy as policy
import operand_proofs as proof
import execution_dimensions as dims
from execution_dimensions import abi, check, read

TARGET = "zexecute_aarch64_instrs_float_convert_int"
GROUP = "A64_DataProcFPSIMD"
BODY = "c05d891e2285a19f72b6d69dc57ed3e4755a5251beb6bf9b2e8f995606929c92"
REPORT = "165551a9a5084802b11294cdb5ddb126b1ef0c736ab45003314d676da646d368"
HERE = proof.HERE
DRIVER = b"extern int float_probe(void);\nint main(void){ return float_probe(); }\n"


def instrument(model):
    header = ("\nunit "+TARGET+"(int64_t zd, int64_t zfltsizze, int64_t zintsizze, int64_t zn, "
              "enum zFPConvOp zop, int64_t zpart, enum zFPRounding zrounding, bool zis_unsigned)\n{").encode()
    check(model.count(header)==1,"wrong conversion ABI")
    start = model.index(header)
    end = model.index(b"\n}",start+len(header))
    tail = b"\n  return capture_call(zd,zfltsizze,zintsizze,zn,zop,zpart,zrounding,zis_unsigned);"
    return (model[:start]+b"\n"+(HERE/"integrated_float_probe.h").read_bytes()+header+tail+
            model[end:]+b"\n"+(HERE/"integrated_float_main.h").read_bytes())


def compile_probe(folder,gmp,model,files):
    for name,blob in files.items():
        (folder/name).write_bytes(blob)
    (folder/"armv9.c").write_bytes(model)
    (folder/"main.c").write_bytes(DRIVER)
    cmd = ["/usr/bin/clang","-I",gmp.resolve()/"include","-DHAVE_SETCONFIG","-O0"]
    subprocess.run([*cmd,"-Dmain=armv9main","-w","-c","armv9.c"],cwd=folder,check=True)
    subprocess.run([*cmd,"-Wl,-reproducible","armv9.o","main.c",*policy.build.SOURCES,
                    "-L",gmp.resolve()/"lib","-lgmp","-lz","-o","trial"],cwd=folder,check=True)
    return folder/"trial"


def certain(seed,tests):
    """Reject a partly matching guard on the two free register fields."""
    partial = False
    for lo,width,value in tests:
        mask = ((1<<(width or 32))-1)<<lo
        if (seed^(value<<lo)) & mask & ~1023:
            return False
        partial |= bool(mask&1023)
    check(not partial,"route depends on Rd or Rn")
    return True


def first(seed,tag,key,routes,rows):
    check(seed&1023==0,"fixed register field")
    group = next((g for tests,g in routes if certain(seed,tests)),None)
    check(group==GROUP,"earlier A64 route")
    row = next((r for r in rows if r.tag>0 and certain(seed,r.need)),None)
    check(row and not (row.avoid or row.nested or row.invalid) and
          row.tag==tag and row.target==abi.encode(key),"wrong first FPSIMD clause at SEE zero")


def routes(packet,masks):
    groups,_,roots = abi.source.read(packet/"inputs/new/arm-v9.4-a")
    root,rows = roots["A64"],groups[GROUP]
    keys = {tag:k for tag,k,_,_ in masks}
    seeds = [(seed,tag,keys[tag]) for seed,tag,js,mode,_ in requests(masks)
             if js==mode==0]
    check(len(seeds)==129,"wrong number of conversion patterns")
    for seed,tag,key in seeds:
        first(seed,tag,key,root,rows)
    # An earlier unconditional route, a test on Rd, or a shadowing group
    # clause would defeat inference from a direct call to the group decoder.
    for a,b in [([([],"A64_LoadStore"),*root],rows),([([(0,5,0)],GROUP),*root],rows),
                (root,[replace(rows[0],tag=1,need=[]),*rows])]:
        try:
            first(*seeds[0],a,b)
        except ValueError:
            continue
        raise ValueError("accepted changed first route")


def clauses(packet,arm):
    root = packet/"inputs/new/arm-v9.4-a"
    files = {k:read(root/k,12<<20,h).decode() for k,h in abi.source.pin.arm(root,"new")[0]["inputs"]}
    src = files["src/instrs64.sail"]
    code = "\n".join(files.values())
    check("function HaveFP16Ext() = true\n" in code,"FP16 choice")
    _,table = dims.pinned(arm/"compiler/execution-formals",abi.REPORT)
    sites = {k:v for k,v in json.loads(table["sites.json"]).items() if v["target"]==TARGET}
    keys = re.findall(r"^function (decode_\w+_aarch64_instrs_float_convert_int)\b",src,re.M)
    check(len(keys)==len(sites)==14 and set(map(abi.encode,keys))==sites.keys(),"inner decoders")
    masks = []
    for key in keys:
        signature = "\nfunction "+key+" (Rd, Rn, opcode, rmode, ftype, sf) = {"
        start = src.index(signature)+len(signature)
        end = src.index("\n}",start)+2
        body = src[start:end]
        check(proof.digest(body.encode())==BODY,"changed conversion decoder")
        tag = 284+len(masks)
        header = "\n\nfunction clause __DecodeA64_DataProcFPSIMD ((pc, (["
        check(src.startswith(header,end),"nonadjacent clause")
        i = end+len(header)
        mask = "".join(abi.source.BITS[k] for k in src[i:src.index("]",i)].split(", "))
        check(len(mask)==32 and mask[-10:]=="."*10,"incomplete mask")
        tail = f"""] as __opcode)) if SEE < {tag}) = {{
    SEE = {tag};
    let Rd = Slice(__opcode, 0, 5);
    let Rn = Slice(__opcode, 5, 5);
    let opcode = Slice(__opcode, 16, 3);
    let rmode = Slice(__opcode, 19, 2);
    let ftype = Slice(__opcode, 22, 2);
    let sf = Slice(__opcode, 31, 1);
    {key}(Rd, Rn, opcode, rmode, ftype, sf)
}}"""
        check(src.startswith(tail,src.index("]",i)),"clause fields")
        loc = src.count("\n",0,start)+1
        exceptions = [loc+n for n,line in enumerate(body.splitlines()) if "throw(Error_Undefined())" in line]
        check(len(exceptions)==6,"fault inventory")
        calls = sites[abi.encode(key)]["calls"]
        for width,(s,c,_) in zip([16,32,64,128],calls,strict=True):
            check(s==["d",str(width),"intsize","n","op","part","rounding","is_unsigned"] and
                  c[1]==f"INT64_C({width})" and len(c)==8,"wrong conversion call")
        masks.append((tag,key,mask,exceptions))
    routes(packet,masks)
    return masks


def requests(masks):
    seeds = set()
    for tag,key,mask,locations in masks:
        for bits in itertools.product(*[("01" if x=="." else x) for x in mask[:-10]]):
            seed = int("".join(bits),2)<<10
            check(seed not in seeds,"overlapping conversion pattern")
            seeds.add(seed)
            for js,rounding in itertools.product(range(2),range(4)):
                yield seed,tag,js,rounding,locations


def inputs(rows):
    return b"".join(struct.pack("<4I",*r[:4]) for r in rows)


def result(seed,tag,js,fpcr,lines):
    sf,ftype,mode,op = seed>>31,seed>>22&3,seed>>19&3,seed>>16&7
    f,w = [32,64,128,16][ftype],32<<sf
    k,u = 4*(op>>1)+mode,op&1
    def fault(i):
        return bytes([0,lines[i]&255,lines[i]>>8,0,0,0,0])
    if f==128 and k!=13:
        return fault(0)
    if k in (12,13):
        if k==12 and f!=16 and f!=w:
            return fault(2)
        if k==13 and (w!=64 or f!=128):
            return fault(3)
        return bytes([1,64 if k==13 else f,w,2+u,k-12,0,0])
    if k==15 and not js:
        return fault(4)
    check(k in (0,1,2,3,4,8,15),"unexpected operation")
    kind = {4:1,15:4}.get(k,0)
    rounding = {4:fpcr,8:4,15:3}.get(k,mode)
    return bytes([1,f,w,kind,0,rounding,u])


def compare(rows,raw):
    check(len(rows)==1032 and len(raw)==7*len(rows),"wrong record count")
    counts = Counter()
    groups = {}
    for i,row in enumerate(rows):
        r = raw[7*i:7*i+7]
        want = result(*row)
        check(r==want,f"decoder disagreement {row}: {list(r)} vs {list(want)}")
        seed,tag,js,fpcr,lines = row
        group = groups.setdefault(seed,[tag,lines,[]])
        check(group[:2]==[tag,lines] and len(group[2])==js*4+fpcr,"wrong case order")
        group[2].append(list(r))
        if r[0]:
            counts[r[3]] += 1024
        else:
            counts["undefined"] += 1024
    return groups,{str(k):v for k,v in counts.items()}


def generate(groups):
    rows = ",\n  ".join(f"⟨{seed},{lines},{raw}⟩" for seed,(_,lines,raw) in groups.items())
    return """import IntegratedFloat
namespace NiuePay.IntegratedFloat
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

def corpus : List Row := [
  """+rows+"""]

theorem count : corpus.length = 129 := by rfl
theorem allChecked : corpus.all checked = true := by decide
theorem every (r : Row) (h : r ∈ corpus) : checked r = true :=
  List.all_eq_true.mp allChecked r h

theorem invoke (r : Row) (h : r ∈ corpus) (d n : Fin 32) (js : Bool) (rounding : Fin 4) (merge : Bool) :
    let i := (if js then 4 else 0) + rounding.val
    let w := {r with base := r.base + 32*n.val + d.val}
    r.observed[i]? = some (source w i) ∧ assertions merge (source w i) = true := by
  dsimp only
  rw [registers r (every r h)]
  exact calls r (every r h) js rounding merge

#print axioms count
#print axioms allChecked
#print axioms every
#print axioms invoke
end NiuePay.IntegratedFloat
"""


IMPORTS = "import FloatRows\nopen NiuePay.IntegratedFloat\nset_option maxRecDepth 16384"
FALSE = [
    "corpus.length = 130",
    "assertions false [1,128,64,2,0,0,0] = true",
    "assertions true [1,32,64,4,0,3,0] = true",
    "assertions false [1,64,32,3,0,0,0] = true",
    "assertions true [1,16,32,1,0,1,0] = false",
    "assertions false [1,32,32,3,1,0,0] = true",
]
PROBE = "bce5e97a32f4a40915e3a636dd89d820efea35aaf4176cab2cdc39bd87981a18"
EXE = "a90f007d9c33bb9b8ced10460cdcc37f6ac5476ef2b336515161034a157cfcf9"


def check_body(a,model):
    _,sail = policy.source(a.packet)
    c = model.decode()
    check(abi.compare_enum("FPConvOp",sail,c)==["FPConvOp_"+k for k in
          ("CVT_FtoI","CVT_ItoF","MOV_FtoI","MOV_ItoF","CVT_FtoI_JS")],"conversion order")
    check(abi.compare_enum("FPRounding",sail,c)==["FPRounding_"+k for k in
          ("TIEEVEN","POSINF","NEGINF","ZERO","TIEAWAY","ODD")],"rounding order")
    # These exact helper bodies specialize Sail's unspecified rounding
    # on the MOV arms. The unsigned flag there is a literal C false.
    pins = {
        "FPDecodeRounding":("cc855ee891bfa9fcb91e552db8c82a76636defa378288c2fdc8693f69abf7360",
                            "262f166ca72f798a4f09c62220cf61c6d7735733e892465d7de8192ad7b0e3c0"),
        "HaveFJCVTZSExt":("5d5cf07d91e93571abd25c1691248cd3062135e8a2019efe9544cc90d7bb9cfc",
                          "2a57499986b8c324709733c184757b9320c57d923f7ea5ee388d1319282181c2"),
        "FPRoundingMode":("8e4f9c5df5b6f0647ee758c35e6ec4e643685f28ebab0ed161cfc1ed3334a754",
                          "6b8fde73330f2c7f911890b1ade46a86f03054f389d8ccf9fdeb517d04cd6e0a"),
        "undefined_FPRounding":(None,"33e7f37bf108979345fe39936d38238678bfdc68842725e31ff4bbcc03af994f")}
    spans = abi.census.index(model)
    groups,misses,roots = abi.source.read(a.packet/"inputs/new/arm-v9.4-a")
    def decoder(name):
        return dispatch_c.Reader(name,model[spans["z__Decode"+name]]).read()
    rows,miss = decoder(GROUP)
    check(miss==misses[GROUP] and audit.converted(rows)==groups[GROUP],
          "different FPSIMD dispatch")
    root,miss = decoder("A64")
    # The generated final arm is unconditional. The Sail first-match
    # check independently establishes its positive guard on every seed.
    check(miss is None and audit.converted_routes(root)==
          [*roots["A64"][:-1],([],roots["A64"][-1][1])],"different A64 dispatch")
    for name,(s,h) in pins.items():
        if s:
            fn, = re.findall("^function "+name+r" [^\n]+\n.*?^}",sail,re.S|re.M)
            check(proof.digest(fn.encode())==s,"changed source "+name)
        check(proof.digest(model[spans["z"+name]].strip())==h,"changed helper "+name)
    for k in json.loads(dims.pinned(a.arm/"compiler/execution-formals",abi.REPORT)[1]["sites.json"]):
        if k.startswith("zdecode_") and k.endswith("_aarch64_instrs_float_convert_int"):
            check(model[spans[k]].count(b"zis_unsigned = false;")==1,"MOV flag")
    start = sail.index("function "+TARGET[1:]+" ")
    span = sail[start:sail.index("\n}",start)+2]
    check(proof.digest(span.encode())=="8803ee8ce4058370ea3e6545c963597577cb5589b66647983bd5774eb6099b29",
          "execution assertions changed")
    _,data = dims.pinned(a.effects/"values",effect_graph.VALUE_REPORT)
    tree = json.loads(data["targets.json"])[TARGET]
    check(proof.digest(proof.serialized(tree))=="4aafedf6547967967976a1242bc819ebf1b5c609e5a2cae368e26777076b5e56",
          "execution projection changed")


def evidence(a,model,observed):
    check_body(a,model)
    masks = clauses(a.packet,a.arm)
    rows = list(requests(masks))
    groups,coverage = compare(rows,observed)
    reached = sorted({(r[1],observed[7*i+1]) for i,r in enumerate(rows) if observed[7*i]})
    check(len(groups)==129 and len(reached)==40,"unexpected reachable calls")
    edits = []
    for j in (1,2,3,4,5,6,next(i*7 for i in range(len(rows)) if not observed[7*i])+1):
        bad = bytearray(observed)
        bad[j] ^= 1
        try:
            compare(rows,bytes(bad))
        except ValueError:
            edits.append(j)
        else:
            raise ValueError("changed argument accepted")
    modules = dict(IntegratedFloat=(HERE/"IntegratedFloat.lean").read_text(),FloatRows=generate(groups))
    tables = dict(masks=masks,reached=reached)
    report = dict(policy=policy.REPORT,execution=effect_graph.VALUE_REPORT,abi=abi.REPORT,
                  source=BODY,model=PROBE,exe=EXE,coverage=coverage,controls=edits,inputs=len(rows),
                  registers=1024,decoders=len(masks),calls=56,reached=len(reached))
    blobs = {"probe.h":(HERE/"integrated_float_probe.h").read_bytes(),
             "main.h":(HERE/"integrated_float_main.h").read_bytes(),
             "main.c":DRIVER,"inputs.bin":inputs(rows),"observed.bin":observed}
    print(coverage,len(reached),"reached static calls",flush=True)
    proof.seal(a,REPORT,modules,tables,report,IMPORTS,FALSE,blobs)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("packet","arm","effects","gmp","lean-bin"):
        p.add_argument("--"+name,type=Path,required=name not in ("gmp","lean-bin"))
    m = p.add_mutually_exclusive_group(required=True)
    m.add_argument("--out",type=Path)
    m.add_argument("--archive",type=Path)
    a = p.parse_args()
    model,files,_,_ = policy.inputs(a.packet,a.arm)
    probe = instrument(model)
    check(proof.digest(probe)==PROBE,"wrong observer model")
    if a.out:
        check(a.gmp and a.lean_bin,"provide --gmp and --lean-bin")
        with TemporaryDirectory() as tmp:
            exe = compile_probe(Path(tmp),a.gmp,probe,files)
            check(proof.digest(exe.read_bytes())==EXE,"wrong observer link")
            data = inputs(requests(clauses(a.packet,a.arm)))
            r = subprocess.run([exe],input=data,check=True,capture_output=True,cwd=tmp,timeout=240)
            check(not r.stderr,"unexpected observer diagnostic")
            observed = r.stdout
    else:
        observed = read(a.archive/"observed.bin",1<<16)
    evidence(a,model,observed)


if __name__=="__main__":
    main()
