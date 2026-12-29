"""Authenticate the source, dispatch routes and entry to each MOPS setup."""
import json
import re
from pathlib import Path

import dispatch_c
import dispatch_audit as audit
import effect_mops
import execution_dimensions as dims
from execution_dimensions import abi, check, read
from operand_proofs import digest, run_checker, serialized


KIND = ("cpy","cpyf","set","setg")
REGS = (31<<16)|(31<<5)|31
SETUP = "reconciliation/mops_setup"
TEMPLATES = Path(__file__).with_name("mops_setup")


def expressions(kind,src,body):
    prologue,continuation = json.loads(run_checker(SETUP,["source",kind],[src.encode()]))
    effect = json.loads(run_checker(SETUP,["extract",kind],[body]))
    gate = json.loads(run_checker(SETUP,["evaluate",kind],[body]))
    return effect | {"source":prologue}, gate | {"source":continuation}


def equations(tables):
    files = {}
    for name,mode,key in (("IntegratedMemoryExtracted","setup-lean","effects"),
                          ("IntegratedMemoryGate","gate-lean","resume")):
        template = (TEMPLATES/(name+".lean.in")).read_bytes()
        files[name] = run_checker(SETUP,[mode],[serialized(tables[key]),template]).decode()
    return files


def certain(word,tests):
    """Check a conjunction on the entire cube of three free register fields."""
    unknown = False
    for lo,width,val in tests:
        mask = ((1<<(width or 32))-1)<<lo
        if (word^(val<<lo))&mask&~REGS:
            return False
        unknown |= bool(mask&REGS)
    check(not unknown,"opcode route depends on register bits")
    return True


def first(word,rows,see):
    for r in rows:
        if r.tag>see and certain(word,r.need):
            check(not (r.avoid or r.invalid or r.nested),"additional selector predicate")
            return r.tag
    raise ValueError("no LoadStore route")


def binding(word,routes,rows,tags,k,o,stage,sz):
    path = next(t for tests,t in routes if certain(word,tests))
    check(path=="A64_LoadStore" and not word&REGS,"wrong root route")
    tag = first(word,rows,0)
    expected = tags[k,o]
    if k>=2:
        check(word>>22 & 3 == 3 and tag==tags[3-k,stage*4+o],"missing copy retry")
        if not sz:
            check(first(word,rows,tag)==expected,"wrong SET retry")
            return [tag,expected]
    else:
        check(tag==expected,"wrong copy tag")
    return [tag]


def function(text,name):
    pos = text.index("function "+name[1:]+" ")
    return text[pos:text.index("\n}",pos)+2]


def decode(src,body,k,target):
    copy = k<2
    feature = ["HaveFeatMOPS"]+(["HaveMTEExt"] if k==3 else [])
    stages = ["Prologue","Main","Epilogue"]
    conds = ["s == n","s == d","n == d","d == 31"]+(["s == 31"] if copy else [])+["n == 31"]
    check(re.findall(r"(HaveFeatMOPS|HaveMTEExt)\(\)",src)==feature and
          re.findall(r"z(HaveFeatMOPS|HaveMTEExt)\(UNIT\)",body)==feature,"feature check")
    check(re.findall(r"\b([snd] == (?:[snd]|31))\b",src)==conds and
          re.findall(r"\((z[snd] == (?:z[snd]|INT64_C\(31\)))\)",body)==
          ["z"+x[:5]+("INT64_C(31)" if x.endswith("31") else "z"+x[-1]) for x in conds],
          "operand guard")
    check(re.findall(r"stage = MOPSStage_(\w+)",src)==stages and
          re.findall(r"zstage = zMOPSStage_(\w+)",body)==stages and
          re.findall(r"0b([01]{2}) =>",src)==["00","01","10"] and
          re.findall(r"zb__\d == UINT64_C\(0b([01]{2})\)",body)==["00","01","10"],"stage arms")
    args = re.findall(target+r"\(zd, zn, zoptions_name, zs, (zstageshadowz3\d+)\)",body)
    check(len(args)==1 and args[0]+" = zstage;" in body and
          target[1:]+"(d, n, options_name, s, stage)" in src,"stage call")
    check(src.index("sz != 0b00")<src.index("stage = MOPSStage_Prologue") and
          body.index("(zszz != UINT64_C(0b00))")<body.index("zstage = zMOPSStage_Prologue") and
          ("throw(Error_See(" in src)==("zError_See(" in body)==copy and
          "zConstrainUnpredictable(zUnpredictable_MOPSOVERLAP31)" in body and
          "assert(c == Constraint_UNDEF | c == Constraint_NOP)" in src,"decode exits")
    if copy:
        check("match op1 {" in src and "options_name : bits(4) = op2;" in src and
              body.count("= zop1;")==3 and "zoptions_name = zop2;" in body,"copy options")
    else:
        check("match op2[3 .. 2] {" in src and "options_name : bits(2) = op2[1 .. 0];" in src
              and re.findall(r"64 - 2\) & \(zop2 >> INT64_C\((\d+)\)",body)==["0","2"],"set options")


def assumptions(sail,model,spans):
    check(sail["src/mem.sail"].count("function PhysMemTagWrite (desc, accdesc, data) = {\n"
        "  // TODO\n  return undefined;\n}")==2 and
        b" = zundefined_PhysMemRetStatus(UNIT);" in model[spans["zPhysMemTagWrite"]],
        "recheck physical tag assumptions")
    check(re.search(rb"(\w+) = INT64_C\(16\);\s+zTAG_GRANULE = \1;",model),"tag granule")
    choices = {}
    for name in ["MemCpyDirectionChoice","MemCpyZeroSizeCheck","MemSetZeroSizeCheck",
                 "MemCpyParametersIllformedE","MemCpyParametersIllformedM",
                 "MemSetParametersIllformedE","MemSetParametersIllformedM",
                 "CPYPreSizeChoice","CPYPostSizeChoice","SETPreSizeChoice","SETPostSizeChoice"]:
        isbool = not name.endswith("SizeChoice")
        source = function(sail["src/stubs.sail"],"z"+name)
        unknown = "__UNKNOWN_boolean()" if isbool else "__UNKNOWN_bits(64)"
        check("return("+unknown+")" in source,"source choice")
        if name.endswith("ZeroSizeCheck"):
            group = effect_mops.TARGETS[:2] if name.startswith("MemCpy") else effect_mops.TARGETS[2:]
            check(all(model[spans[k]].count(b"zzzero_sizze_exceptions = false;")==1 for k in group),
                  "inlined zero check")
            choices[name] = False
            continue
        body = model[spans["z"+name.replace("Size","Sizze")]].decode()
        val = "false" if isbool else "UINT64_C(0x0000000000000000)"
        m = re.findall(r"(\w+) = "+re.escape(val)+r";",body)
        check(len(m)==1 and "return "+m[0]+";" in body,"generated choice")
        choices[name] = False if isbool else 0
    return choices


def checked(a,model):
    _,tables = dims.pinned(a.effects/"mops",effect_mops.REPORT)
    sites = json.loads(tables["sites.json"])
    calls = {site[0]:(idx,site[2]) for idx,site in sites if site[1]==0}
    check(len(calls)==len(sites)==40,"previous MOPS sites")
    root = a.packet/"inputs/new/arm-v9.4-a"
    inputs = dict(abi.source.pin.arm(root,"new")[0]["inputs"])
    sail = {name:read(root/name,12<<20,inputs[name]).decode() for name in
            ("src/instrs64.sail","src/mem.sail","src/stubs.sail")}
    groups,misses,roots = dispatch_c.read_source(root)
    spans = abi.census.index(model)
    def reader(entry):
        return dispatch_c.Reader(entry,model[spans["z__Decode"+entry]]).read()
    group = "A64_LoadStore"
    raw,miss = reader(group)
    rows = groups[group]
    check(miss==misses[group] and rows==audit.converted(raw),"different LoadStore route")
    raw,miss = reader("A64")
    routes = audit.converted_routes(raw)
    check(miss is None and routes==[*roots["A64"][:-1],([],roots["A64"][-1][1])],"A64 root")
    labels,selectors = [],[]
    for row in rows:
        if "mcpymset" not in row.target:
            continue
        k = KIND.index(row.target.split("_")[-1])
        o = row.need[-1][-1]>>2
        fields = [(0,5),(5,5),(12,4),(16,5)]+([(22,2)] if k<2 else [])+[(30,2)]
        check(row.fields==fields,"register slicing")
        idx,target = calls[row.target]
        check(target==effect_mops.TARGETS[k],"wrong handler")
        src,body = function(sail["src/instrs64.sail"],row.target),model[spans[row.target]]
        decode(src,body.decode(),k,target)
        labels.append(dict(site=idx,decode=row.target,execute=target,kind=k,option=o,tag=row.tag,
                           source=digest(src.encode()),generated=digest(body)))
        selectors.append((k,o,row.tag))
    tags = {(k,o):tag for k,o,tag in selectors}
    check(len(selectors)==len(tags)==40 and set(tags)==
          {(k,o) for k in range(4) for o in range(16 if k<2 else 4)},"missing selector")
    words = []
    opcodes = run_checker("reconciliation/mops_trials", ["opcodes"], [serialized(selectors)])
    for k,o,stage,width,word in json.loads(opcodes):
        path = binding(word,routes,rows,tags,k,o,stage,width)
        words.append((k,o,stage,width,word,path))
    check(len({r[4] for r in words})==480,"opcode collision")
    effects,gates = [],[]
    for kind,target in zip(KIND,effect_mops.TARGETS,strict=True):
        src = function(sail["src/instrs64.sail"],target)
        row,gate = expressions(kind,src,model[spans[target]])
        effects.append(row)
        gates.append(gate)
    return selectors,dict(sites=labels,words=words,effects=effects,resume=gates,
                          choices=assumptions(sail,model,spans))
