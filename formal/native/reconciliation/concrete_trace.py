"""Observe generated execution bodies at their actual helper boundaries."""
from collections import Counter
import json
from pathlib import Path
import re

from execution_dimensions import check
from operand_proofs import run_checker, serialized


def walk(x):
    if isinstance(x,list):
        if x and isinstance(x[0],str):
            yield x
        for child in x:
            yield from walk(child)


def name(x):
    check(x.startswith("z"),"missing Sail prefix "+x)
    return x[1:].replace("zz","z")


def emit(x):
    return f'out("{x} ");'


class Schema:
    def __init__(self,c,s):
        self.source = s
        self.enums = {k:v.split(", ") for k,v in re.findall(r"^enum (z\w+) \{ ([^}]+) \};",c,re.M)}
        self.structs = dict(re.findall(r"^struct (z\w+) \{([^}]+)\};",c,re.M))
        self.globals = {k:t for t,k in re.findall(r"^(\w+(?: \w+)?) (z\w+);$",c,re.M)}
        self.registers = dict(re.findall(r"^register (\w+) : ([^\n]+)",s,re.M))
        self.fields = {a:dict(re.findall(r"(\w+)\s*:\s*([^,\s]+)",b))
                       for a,b in re.findall(r"^struct (\w+) = \{([^}]+)\}",s,re.M)}
        self.vals = {k:" ".join(v.split()) for k,v in
                     re.findall(r"^val (\w+)\s*:\s*(.*(?:\n[ \t]+[^\n]+)*)",s,re.M)}
        self.widths = {a:int(b) for a,b in re.findall(r"^(?:bitfield|type) (\w+) (?:=|:) bits\((\d+)\)",s,re.M)}
        self.defs = {}
        self.tuples = {"ztuple_z8z5bvzCz0z5bv4z9":[0,4],
                       "ztuple_z8z5sbv64zCz0z5bv1z9":[0,1],
                       "ztuple_z8z5bv4zCz0z5bvz9":[4,0],
                       "ztuple_z8z5bvzCz0z5boolz9":[0,0]}

    def width(self,typ):
        if typ in self.widths:
            return self.widths[typ]
        match = re.fullmatch(r"bits\((\d+)\)",typ)
        check(match,"unresolved bits type "+repr(typ))
        return int(match[1])

    def show(self,t,x,w=None):
        if t in ("uint64_t","fbits"):
            check(isinstance(w,int) and 0<w<=64,"missing fixed-width type")
            return f'out("b{w}:%llx ",(unsigned long long)({x}));'
        if t=="real":
            return f'gmp_fprintf(stream,"q%Qd ",{x});'
        if t=="sail_int":
            return f'gmp_fprintf(stream,"i%Zd ",{x});'
        if t=="int64_t":
            return f'out("i%lld ",(long long)({x}));'
        if t=="sbits":
            return f'out("b%llu:%llx ",(unsigned long long)({x}).len,(unsigned long long)({x}).bits);'
        if t=="lbits":
            return f'gmp_fprintf(stream,"b%lu:%Zx ",(unsigned long)({x}).len,*({x}).bits);'
        if t=="unit":
            return f'if(({x})!=UNIT) _exit(61); '+emit("u")
        if t=="bool":
            return f'out(({x})?"t ":"f ");'
        kind,key = t.split()
        if key not in self.defs:
            if kind=="enum":
                cases = [f'case {k}: {emit("e"+name(k))} break;' for k in self.enums[key]]
                body = ["switch(v) {",*cases,"default: _exit(62); }"]
            else:
                members = [i.strip().rsplit(" ",1) for i in self.structs[key].split(";") if i.strip()]
                if key=="zTMState":
                    members = [m for m in members if m[1] in ("zdepth","zRt","znPC")]
                    check(len(members)==3,"TM depth")
                tup = self.tuples.get(key)
                body = [emit(("p" if tup else "r")+str(len(members)))]
                for i,(typ,k) in enumerate(members):
                    field = name(k)
                    if not tup:
                        body.append(emit(field))
                    width = None
                    if typ=="uint64_t":
                        if tup:
                            width = tup[i]
                        elif field=="bits":
                            width = self.width(name(key))
                        else:
                            width = self.width(self.fields[name(key)][field])
                    body.append(self.show(typ,"v."+k,width))
            self.defs[key] = "\n".join([f"static void dump_{key}({t} v) {{",*body,"}"])
        return "dump_"+key+"("+x+");"

    @staticmethod
    def signature(k,header):
        args = header.split("(",1)[1][:-1].split(", ")
        types,ids = zip(*(a.rsplit(" ",1) for a in args))
        ret = header.split(" "+k+"(")[0]
        n = int(ret=="void")
        check(n==int(ids[0].startswith("*")),header)
        return ret,n,types,ids

    def wrappers(self,keys,headers):
        # Exclude output pointers when numbering fixed-width inputs.
        plans = [self.signature(k,headers[k]) for k in keys]
        calls = [[k,types[n:]] for k,(_,n,types,_) in zip(keys,plans,strict=True)]
        widths = json.loads(run_checker("reconciliation/concrete_abi",["widths"],
            [serialized([calls,self.vals,self.widths]),self.source.encode()]))
        return [self.wrapper(k,headers[k],plan,ws)
                for k,plan,ws in zip(keys,plans,widths,strict=True)]

    def wrapper(self,k,header,plan,widths):
        ret,n,types,ids = plan
        result = types[0] if n else ret
        args = ",".join(i.lstrip("*") for i in ids)
        lines = [header.replace(" "+k+"("," trace_"+k+"(")+" {",
                 'observe();',emit("call "+name(k)+" "+str(len(ids)-n))]
        for typ,i,w in zip(types[n:],ids[n:],widths,strict=True):
            lines.append(self.show(typ,i,w))
        lines.append(("" if n else ret+" answer = ")+k+"("+args+");")
        width = None
        if result in ("uint64_t","fbits"):
            width = self.width(self.vals[name(k)].split("->")[-1].strip())
        lines += ['if(have_exception) out("fault %d ",(int)current_exception->kind); else {',
                  self.show(result,ids[0] if n else "answer",width),"}","observe();"]
        if not n:
            lines.append("return answer;")
        return "\n".join(lines+["}"])

    def observe(self,programs):
        uses = {}
        for i,p in enumerate(programs.values()):
            for expr in walk(p):
                if expr[0] in ("read","write"):
                    key = expr[2 if expr[0]=="read" else 1].split(".")[0]
                    uses.setdefault(key,set()).add(i)
        lines = ['static void observe(void) {']
        for key,indices in sorted(uses.items()):
            typ = self.globals[key]
            width = self.width(self.registers[name(key)]) if typ=="uint64_t" else None
            lines += ["switch(target) {", " ".join(f"case {i}:" for i in sorted(indices)),
                      emit("reg "+name(key)),self.show(typ,key,width),"break; }"]
        return "\n".join(lines+['out(". ");','}'])



def parameters(key,sig,schema):
    args = []
    shows = []
    if sig["unit_formal"]:
        return "UNIT",emit("u")
    for j,(n,_,typ,c) in enumerate(sig["parameters"]):
        x = f"args[{j}]"
        w = None
        if c=="sail_int":
            x = f"number[{j}]"
        elif c in ("sbits","lbits","uint64_t"):
            width = typ[5:-1]
            if width.startswith("'"):
                pos, = (a for a,p in enumerate(sig["parameters"]) if p[0]==width[1:])
                w = f"args[{pos}]"
            else:
                w = int(width)
            if c=="sbits":
                x = f"((sbits){{{w},{x}}})"
            elif c=="lbits":
                x = f"((lbits){{{w},&number[{j}]}})"
        args.append(x)
        if w and not isinstance(w,int) and c=="uint64_t":
            raise ValueError(key)
        shows.append(schema.show(c,x,w))
    return ",".join(args)," ".join(shows)


def observer(schema,programs,sigs,headers,bodies):
    helpers = {e[2] for p in programs.values() for e in walk(p) if e[0]=="call"}
    helpers -= {"assert","zError_Undefined","zError_Unpredictable"}
    wrappers = schema.wrappers(sorted(helpers),headers)
    observe = schema.observe(programs)
    cases,both = [],[]
    counts = Counter()
    for i,(k,p) in enumerate(programs.items()):
        def replace(match):
            symbol = match[1]
            if symbol==k or symbol in helpers:
                counts[symbol] += 1
                return "trace_"+symbol+"("
            return match[0]
        both.append(re.sub(r"\b(z\w+)\(",replace,bodies[k]))
        sig = sigs[k]
        args,shows = parameters(k,sig,schema)
        count = len(sig["parameters"]) or 1
        cases += [f"case {i}:",
                  f'out("{sig["name"]} {count} "); {shows} observe();',
                  f"result=traced ? trace_{k}({args}) : {k}({args}); break;"]
    check(counts==Counter(programs.keys())+Counter(
        e[2] for p in programs.values() for e in walk(p) if e[0]=="call" and e[2] in helpers),
        "missing or unexpected wrapper site")
    code = (Path(__file__).with_name("concrete_trace.c")).read_text()
    for key,lines in (("definitions",schema.defs.values()),("observe",[observe]),
                      ("wrappers",wrappers),("bodies",both),("cases",cases),
                      ("gprs",[",".join(f"&zR{j}" for j in range(31))])):
        token = "/* "+key+" */"
        check(code.count(token)==1,key)
        code = code.replace(token,"\n".join(lines))
    return code.encode()



def direct(schema,programs,sigs,bodies,c):
    """Independently link the same inputs and snapshot with the pinned object."""
    observe = schema.observe(programs)
    cases = []
    for i,k in enumerate(programs):
        sig = sigs[k]
        args,shows = parameters(k,sig,schema)
        count = len(sig["parameters"]) or 1
        cases += [f"case {i}:",
                  f'out("{sig["name"]} {count} "); {shows} observe();',
                  f"result={k}({args}); break;"]
    uses = {e[2 if e[0]=="read" else 1].split(".")[0]
            for p in programs.values() for e in walk(p) if e[0] in ("read","write")}
    uses.update(("zCPTR_EL3","zZCR_EL3","zSMCR_EL3","zTCR_EL3","zCPACR_EL1","zFPEXC32_EL2",
                 "zPSTATE","z__currentCond","z__ThisInstr","z__ThisInstrEnc","z__BranchTaken",
                 "z_PC","zSP_EL0","z_Z","z_P","z_ZA","z_ZT0","zFPSR"))
    uses.update(f"zR{j}" for j in range(31))
    names = {schema.globals[k].split()[1] for k in uses if " " in schema.globals[k]}
    names.update(schema.defs)
    code = ['#include "sail.h"','#include <stdio.h>','#include <stdlib.h>']
    for key in ("zz5vecz8z5bvz9","zz5vecz8z5bv64z9"):
        code += [f"struct {key} {{"+schema.structs[key]+"};", f"typedef struct {key} {key};"]
    for key in sorted(names):
        if key in schema.enums:
            code.append("enum "+key+" { "+", ".join(schema.enums[key])+" };")
        else:
            code.append("struct "+key+" {"+schema.structs[key]+"};")
    code.append(c[c.index("enum kind_zexception {"):c.index("static void CREATE(zexception)")])
    code += ["extern bool have_exception;", "extern struct zexception *current_exception;",
             "extern void model_init(void);","extern void model_fini(void);",
             "extern unit z__InitSystem(unit);"]
    code += ["extern "+schema.globals[k]+" "+k+";" for k in sorted(uses)]
    code += [bodies[k].splitlines()[0]+";" for k in programs]
    harness = (Path(__file__).with_name("concrete_trace.c")).read_text()
    for key,lines in (("definitions",schema.defs.values()),("observe",[observe]),("wrappers",[]),
                      ("bodies",[]),("cases",cases),("gprs",[",".join(f"&zR{j}" for j in range(31))])):
        harness = harness.replace("/* "+key+" */","\n".join(lines))
    return ("\n".join(code)+"\n"+harness).encode()


INITIAL = "reconciliation/initial_bank"
MODE_FILE = Path(__file__).with_name("initial_bank") / "modes.json"
MODES = json.loads(MODE_FILE.read_bytes())


def bank_schema(schema):
    return dict(enums=schema.enums,structs=schema.structs,globals=schema.globals,
                registers=schema.registers,widths=schema.widths,
                transaction=schema.fields["TMState"])


def bank_driver(raw,types,source):
    projection = bank_schema(Schema(types,source))
    data = run_checker(INITIAL,["driver"],[
        raw,types.encode(),source.encode(),serialized(projection),serialized(MODES)])
    selected,driver = data.split(b"\n",1)
    return driver,json.loads(selected)


def bank_requests(plain,commands,*,controls=False):
    return run_checker(INITIAL,["suite" if controls else "requests"],[plain,commands])
