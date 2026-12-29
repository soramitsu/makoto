"""Pair the branch paths for nonlocal events in the inner Arm decoders."""
import json
import re

import execution_provenance as ep
import execution_writes_paths as paths
from open_operands import abi,check,dims,read
import operand_proofs as proof

INSERT = "zdecode_ins_advsimd_elt_aarch64_instrs_vector_transfer_vector_insert"
SPECIAL = ("EndOfInstruction","SetBTypeCompatible","Unreachable","CheckMOPSEnabled",
           "AArch64_CheckSystemAccess","AArch64_SystemAccessTrap","AdvSIMDExpandImm",
           "DecodeBitMasks")
KINDS = ("Undefined","Unpredictable","See")


def corpus(args):
    tree = args.packet/"inputs/new/arm-v9.4-a"
    files = {k:read(tree/k,12<<20,h).decode()
             for k,h in abi.source.pin.arm(tree,"new")[0]["inputs"]}
    _,bodies = abi.source_syntax(files)
    shapes = abi.dec.read_source({k:files[k] for k in abi.source.INSTRUCTIONS})
    info,raw = dims.pinned(args.arm/"compiler/execution-formals",abi.REPORT)
    forms,dispatch = dims.pinned(args.arm/"compiler/formals",abi.dec.REPORT)
    _,closed = dims.pinned(args.operands/"sites",proof.SITE_REPORT)
    sites = json.loads(raw["sites.json"])
    bindings = json.loads(dispatch["bindings.json"])
    order = json.loads(closed["labels.json"])
    check([[k,i,r["target"]] for k,r in sites.items() for i in range(len(r["calls"]))] == order,
          "unmatched site order")
    model = read(args.arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",512<<20,abi.dec.MODEL)
    spans = abi.census.index(model)
    result = {}
    for k,r in sites.items():
        target,actuals,body = bodies[k]
        check(target == r["target"] and actuals == [xs for xs,_,_ in r["calls"]]+r["pruned"],
              "other source call")
        shape = shapes[k]
        check(abi.dec.shape(shape.args)==shape.pattern and
              bindings[k]["slices"]==list(map(list,shape.slices)),"incorrect fields")
        fields = dict(zip(map(abi.encode,shape.args),shape.slices,strict=True))
        code = model[spans[k]].decode()
        params,_ = abi.head(code,k)
        if fields:
            check(params == ", ".join("uint64_t "+y for y in fields),"decoder argument order")
        check([(y,z.split(", ")) for _,y,z in abi.CALL.findall(code)] ==
              [(target,ys or ["UNIT"]) for _,ys,_ in r["calls"]],"other emitted call")
        result[k] = body,code,fields
    return result,info,files,model,spans


def adapt_source(text):
    # Four positive arms in the packed VMRS test.
    return text.replace("""(match reg {
          [bitzero, bitzero, bitzero, _] => true,
          0b0101 => true,
          [bitzero, bitone, bitone, _] => true,
          0b1000 => true,
          _ => false
        }) : bool""","vmrs(reg)")


def adapt_c(k,code):
    if k == INSERT:
        # Both labels are unreferenced remnants of the two impossible arms.
        for label in ("case_70768","case_70767"):
            check(code.count(label)==2 and label+", " in code and label+": ;" in code,
                  "reachable pruned arm")
            code = code.replace(label+", ","").replace(label+": ;","")
    return code


def observe_source(k,text):
    s = adapt_source(text)
    # Keep the assertions within the FP constant expression arms. Flatten
    # only the definition, retaining the original branch test on the bit.
    s = s.replace("let imm : bits('esize) = if i1 == 0b0 then Zeros(esize) else {",
                  "if i1 == 0b0 then {\n        ()\n    } else {")
    s = s.replace("let imm : bits('esize) = if i1 == 0b0 then {","if i1 == 0b0 then {")
    s = paths.normalize(s.replace("assert(","site_assert("))
    marked = []
    for raw in s.splitlines():
        line = raw.strip()
        if (line.startswith(("throw(","site_assert(")) or
                any(name+"(" in line for name in SPECIAL)):
            raw = "execute_#"+line
        marked.append(raw)
    events = []
    for path,n,what in paths.source_paths("\n".join(marked))["#calls"]:
        if what.startswith("execute_#"):
            raw = what[len("execute_#"):]
            if raw.startswith("throw("):
                m = re.fullmatch(r'throw\(Error_(\w+)\((.*)\)\)',raw)
                check(m and m[1] in KINDS,"unknown exception")
                event = m[1],m[2]
            elif raw.startswith("site_assert("):
                event = "assert",raw[12:-1]
            else:
                name, = [x for x in SPECIAL if x+"(" in raw]
                event = name,raw
        else:
            event = "call",what
        events.append((event,path,n))
    return events


def observe_c(flow):
    events = []
    for n,l in enumerate(flow.lines):
        if "zexecute_" in l:
            event = "call",l
        elif m := re.fullmatch(r'zError_(\w+)\(&z\w+, (.+)\);',l):
            event = m[1],"" if m[2]=="UNIT" else m[2]
        elif m := re.fullmatch(r'z\w+ = sail_assert\((\w+), "src/[^"]+"\);',l):
            event = "assert",m[1]
        elif any("z"+x+"(" in l for x in SPECIAL):
            name, = [x for x in SPECIAL if "z"+x+"(" in l]
            event = name,l
        else:
            continue
        events.append((event,flow.paths[n],n))
    return events
