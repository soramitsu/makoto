"""Bind word masks and MOPS cutoff observations to the projected programs."""
from collections import Counter,defaultdict
import json
import re

import effect_graph as graph
import effect_values as values
import operand_proofs as proof
from dispatch_formals import encode
from open_operands import abi,check,dims,read

REPORT = "ca8c55ec261c20afb62b8a327b1de36ddeb53c4ad74e61b6fb658f05793f8edb"
IMPORTS = "import EffectRuntimeRows\nopen NiuePay.EffectRuntime NiuePay.EffectProgram"
FALSE = [
    "indices true 1 0 = [1]",
    "next 13 0 < 13",
    "next (-4) 1 = -5",
    "applyOp .add (65535#16) 1 = 65535",
    "applyOp .sub (0#32) 1 = 0",
    "applyOp .inv (0#56) 0 = 0",
    "cutoff = 275",
]

CAST = re.compile(r"CONVERT_OF\((lbits|sbits), fbits\)\((?:&(\w+), )?(\w+), UINT64_C\((\d+)\) *, true\)")
WIDTH = re.compile(r"\b(\w+)\s*:\s*bits\((\d+)\)")


def conversions(s,c,sig):
    env = defaultdict(set)
    for name,width in WIDTH.findall(s):
        env[encode(name)].add(int(width))
    for _,key,ty,_ in sig["parameters"]:
        match = re.fullmatch(r"bits\((\d+)\)",ty)
        if match:
            env[key].add(int(match[1]))
    result = []
    for match in CAST.finditer(c):
        ty,_,key,value = match.groups()
        width = int(value)
        check(width<=64,"oversized fixed bitvector")
        lengths = env.get(key,set())
        direct = len(lengths)==1
        if direct:
            check(width in lengths,"declared width mismatch")
        result.append((match.start(),key,ty,width,direct))
    return result


def zero(choice,text):
    raw = re.sub(r"\s+"," ",text)
    check(re.fullmatch(
        r"void "+choice+r"\(sail_int \*(\w+), [\w ,*]+\) \{ __label__ [\w, ]+; "
        r"RECREATE\(sail_int\)\(&(\w+)\); "
        r"CONVERT_OF\(sail_int, mach_int\)\(&\2, INT64_C\(0\)\); "
        r"COPY\(sail_int\)\(\(\*\(&\1\)\), \2\); "
        r"(?:goto \w+; |/\* unreachable after return \*/ |\w+: ; )+(?:return; )?\}",raw.strip()),
        "unknown size computation "+choice)


def limits(a):
    tree = a.packet/"inputs/new/arm-v9.4-a"
    pins = dict(abi.source.pin.arm(tree,"new")[0]["inputs"])
    stubs = read(tree/"src/stubs.sail",12<<20,pins["src/stubs.sail"]).decode()
    model = read(a.arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",512<<20,abi.dec.MODEL)
    spans = abi.census.index(model)
    result = {}
    for name in ("CPYSizeChoice","SETSizeChoice"):
        k = encode(name)
        check(re.search(r"function "+name+r" \([\w ,]+\) = \{\s*return\(__UNKNOWN_integer\(\)\)\s*\}",
                        stubs),"different source choice")
        c = model[spans[k]].decode()
        zero(k,c)
        try:
            zero(k,c.replace("INT64_C(0)","INT64_C(1)"))
        except ValueError:
            pass
        else:
            raise ValueError("accepted altered size")
        result[k] = c
    return result


def lean(masks,cutoff):
    text = """import EffectRuntime
namespace NiuePay.EffectRuntime
open EffectProgram
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384
"""
    text += f"def cutoff : Nat := {cutoff}\n"
    text += "def inventory : List (Op × Nat × Nat) := ["
    text += ",\n  ".join(f"(.{op},{w},{mask})" for _,_,op,w,mask in masks)
    text += """]
def good (r : Op × Nat × Nat) := decide (r.2.1 ≤ 64 ∧ r.2.2 = 2^r.2.1-1)
theorem masks : inventory.all good = true := by decide +kernel

theorem all_masks (op : Op) (w mask : Nat) (mem : (op,w,mask) ∈ inventory)
    (x y : BitVec 64) :
    (applyOp op x y &&& BitVec.ofNat 64 mask).toNat =
      (applyOp op (x.setWidth w) (y.setWidth w)).toNat := by
  have h : w ≤ 64 ∧ mask = 2^w-1 := of_decide_eq_true (List.all_eq_true.mp masks _ mem)
  exact masked op w mask h.1 h.2 x y

theorem guarded_program {A B S T : Type} {s : Model A S} {c : Model B T}
    {value : B → A} {state : T → S} (law : Models s c value state)
    (p : Pair) (same : p.c = p.sail) (t : T) :
    project state (run (guarded cutoff c) p.c t) = run (guarded cutoff s) p.sail (state t) :=
  pair (simulation _ law) p same t

#print axioms masks
#print axioms all_masks
#print axioms guarded_program
end NiuePay.EffectRuntime
"""
    return text


def main():
    a = graph.iv.options(__doc__,["packet","arm","inner","values"])
    _,data = dims.pinned(a.values,values.REPORT)
    sigs,_,texts,bodies = graph.inputs(a)
    targets = sorted(json.loads(data["targets.json"]))
    widths = json.loads(data["widths.json"])
    actions = json.loads(data["actions.json"])
    cutoff, = [i for i,x in enumerate(actions) if x==["cutoff"]]
    masks = []
    for k,xs in sorted(widths.items()):
        for idx,(value,m) in enumerate(xs):
            if value!="complement":
                masks.append((k,idx,{"+":"add","-":"sub","not_vec":"inv"}[value[0]],m.bit_length(),m))
    rows = {}
    metrics = Counter()
    for k in targets:
        rows[k] = conversions(texts[k],bodies[k],sigs[k])
        for offset,key,_,width,direct in rows[k]:
            metrics["named"] += 1
            if direct:
                metrics["typed"] += 1
                if "_memory_mcpymset_" in k:
                    metrics["memory"] += 1
                pattern = CAST.match(bodies[k],offset)
                changed = pattern[0].replace(f"UINT64_C({width})",f"UINT64_C({8 if width==64 else 64})")
                try:
                    conversions(texts[k],changed,sigs[k])
                except ValueError:
                    continue
                raise ValueError("accepted changed source width")
    check((len(masks),metrics["named"],metrics["typed"])==(353,4346,2249),"coverage")
    tables = dict(masks=masks,conversions=rows,zero=limits(a))
    files = dict(EffectProgram=data["EffectProgram.lean"].decode(),
                 EffectRuntime=(proof.HERE/"EffectRuntime.lean").read_text(),
                 EffectRuntimeRows=lean(masks,cutoff))
    report = dict(model=abi.dec.MODEL,values=values.REPORT,masks=len(masks),cutoff=cutoff,
                  counts=metrics,mutations=metrics["typed"]+2)
    print(report,flush=True)
    proof.seal(a,REPORT,files,tables,report,IMPORTS,FALSE)


if __name__=="__main__":
    main()
