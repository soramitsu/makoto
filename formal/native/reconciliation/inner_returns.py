"""Check decoder exits and pending-exception transfers on the repaired translation."""
from collections import Counter
import json
from pathlib import Path
import re

import execution_writes_paths as paths
from execution_dimensions import abi,check
import operand_proofs as proof

INSERT,KINDS,SPECIAL = json.loads((proof.HERE/"inner_events/events.json").read_bytes())


class Return:
    def __init__(self,code):
        self.lines = paths.expand(code).splitlines()
        opens,self.ends,self.labels,self.units = [],{},{},set()
        for n,l in enumerate(self.lines):
            if l.endswith("{"):
                opens.append(n)
            elif l=="}":
                self.ends[opens.pop()] = n
            elif l.endswith(": ;"):
                check(l[:-3] not in self.labels,"duplicate exit")
                self.labels[l[:-3]] = n
            elif m := re.fullmatch(r"unit (z\w+);",l):
                self.units.add(m[1])
        check(not opens,"block balance")

    def jump(self,l,n):
        label = l[5:-1]
        dest = self.labels[label]
        check(n<dest,"back edge")
        return dest+1

    def walk(self,n,key,raised):
        steps = []
        if key:
            check(key in self.units,"non-unit call")
        while True:
            line = self.lines[n]
            if line=="}" and self.lines[n+1]=="else {":
                steps.append("skip")
                n = self.ends[n+1]
            elif line=="}" or re.fullmatch(r"(?:end_function|finish_match)_\d+: ;",line):
                pass
            elif re.fullmatch(r"goto finish_match_\d+;",line):
                steps.append("join")
                n = self.jump(line,n)
                continue
            elif re.fullmatch(r"KILL\(\w+\)\(&z\w+\);",line):
                steps.append("drop")
            elif m := re.fullmatch(r"(z\w+) = (z\w+|UNIT);",line):
                check(m[1] in self.units and m[2] in ("UNIT",key),"unexpected unit copy "+line+" "+str(key))
                steps.append("copy")
                key = m[1]
            elif line=="return "+("UNIT" if raised else key)+";":
                return tuple(steps)
            else:
                raise ValueError("other terminal statement "+line+" "+str(key))
            n += 1

    def failure(self,n):
        line = self.lines[n]
        check(re.fullmatch(r"goto end_block_exception_\d+;",line),"bad exception edge "+line)
        return self.walk(self.jump(line,n),None,True)

    def transfers(self):
        for n,l in enumerate(self.lines):
            if m := re.fullmatch(r"(z\w+) = (zexecute_\w+)\(.*\);",l):
                j = n+1
                if self.lines[j]=="if (have_exception) {":
                    pending = self.handler(j)
                    j = self.ends[j]+1
                else:
                    pending = None
                yield m[2],self.walk(j,m[1],False),pending

    def handler(self,j):
        check(self.ends[j]==j+2,"non-atomic exception branch")
        return self.failure(j+1)


    def earlier(self):
        ex,checked = [],[]
        for j,l in enumerate(self.lines):
            if l=="if (have_exception) {":
                self.handler(j)
                if "zexecute_" not in self.lines[j-1]:
                    checked.append(self.lines[j-1])
            if m := re.fullmatch(r'zError_(\w+)\(&(z\w+), (.+)\);',l):
                ty,tmp,v = m.groups()
                line = self.lines[j+3]
                p = re.fullmatch(r'COPY\(sail_string\)\(throw_location, "(src/\S+)"\);',line)
                check(p and self.lines[j-2:j]==["struct zexception "+tmp+";",
                    "CREATE(zexception)(&"+tmp+");"] and self.lines[j+1:j+3]==[
                    "COPY(zexception)(current_exception, "+tmp+");","have_exception = true;"]
                    and self.lines[j+4]=="KILL(zexception)(&"+tmp+");","exception payload "+line)
                n = j+5
                while re.fullmatch(r"KILL\(\w+\)\(&z\w+\);",self.lines[n]):
                    n += 1
                self.failure(n)
                ex.append((ty,"" if v=="UNIT" else v,p[1],n-j-5))
        check(sum(l.count("have_exception") for l in self.lines)==
              len(ex)+self.lines.count("if (have_exception) {"),"other flag use")
        return ex,checked


REPORT = "edd0159ae2828aeaa9c85a2a3de97086b068fd82cf6356a8ba3e0d570f913580"
MAY_THROW = {"z"+k for k in SPECIAL if k not in ("SetBTypeCompatible","Unreachable")}


def locations(files):
    sites = {}
    for file in abi.source.INSTRUCTIONS:
        text = files[file]
        for m in re.finditer(r"^function (decode_\w+) [^=\n]+ = \{\n(.*?)^}",text,re.M|re.S):
            start = text.count("\n",0,m.start(2))+1
            entries = []
            for i,raw in enumerate(m[2].splitlines(),start):
                line = raw.removesuffix(";")
                if "throw(" in line or "assert(" in line:
                    tag = "throw" if "throw(" in line else "assert"
                    if line=="    assert(not_bool((match Rt {":
                        i += 3
                        line = m[2].splitlines()[i-start].removesuffix(";")
                        check(line=="    }) : bool))","other multiline assertion")
                    col = line.index("throw(") if tag=="throw" else len(line)-1
                    entries.append((tag,f"{file}:{i}.{col}-{i}.{len(line)}"))
            sites[abi.encode(m[1])] = entries
    return sites


def live(k,events):
    for j,((name,v),guard,_) in enumerate(events):
        dead = any(q=="HaveFP16Ext()" and not b for q,_,b in guard)
        if dead:
            check(name=="Undefined" and not v,"erased FP16 arm")
        if k==INSERT and 15<=j<len(events)-1:
            check((name=="assert" and v=="false" or name=="call") and
                  any(b and q in (("esize","128"),("esize","256")) for q,_,b in guard),
                  "erased element arm")
            dead = True
        yield name,v,dead


def check_sites(k,events,code,r,where):
    active = []
    origins = iter(where)
    calls = []
    for name,v,dead in live(k,events):
        if name=="call" and not dead:
            calls.append(abi.encode(v.split("(")[0]))
        if name in KINDS or name=="assert":
            kind,loc = next(origins)
            check(kind==("assert" if name=="assert" else "throw"),"source span order")
            if not dead:
                active.append((name,v,loc))
    check(next(origins,None) is None,"extra source span")
    payloads,checked = r.earlier()
    expected = [(n,v,p) for n,v,p in active if n in KINDS]
    check([row[:3] for row in payloads]==expected,"exception span or payload "+k)
    asserts = re.findall(r'sail_assert\(\w+, "([^"]+)"\);',code)
    check(asserts==[loc for n,_,loc in active if n=="assert"],"assertion span "+k)
    check(len(asserts)==code.count("sail_assert(") and
          len(expected)==code.count("throw_location"),"missing locations")
    helpers = [next(x for x in MAY_THROW if x+"(" in l) for l in checked]
    check(Counter(helpers)==Counter({k:code.count(k+"(") for k in MAY_THROW}),"unchecked helper")
    steps = list(r.transfers())
    check([step[0] for step in steps]==calls and len(steps)==code.count("zexecute_"),"execution order")
    return steps,payloads,helpers,len(asserts)


def identifiers(raw):
    body = re.sub(r'/\*.*?\*/|"(?:[^"\\]|\\.)*"',' ',raw[raw.index("{"):],flags=re.S)
    check(not re.search(r'\)\s*\(\s*\*|\(\s*\*\s*\w+\s*\)\s*\(',body),"indirect call")
    return set(re.findall(r"\b(\w+)\s*\(",body))


def close(roots,model,spans):
    queue = list(sorted(roots))
    graph = {}
    external = set()
    for key in queue:
        if key in graph:
            continue
        raw = model[spans[key]].decode()
        check("have_exception" not in raw,"possible flag mutation "+key)
        calls = identifiers(raw)
        internal = calls & spans.keys()
        graph[key] = sorted(internal)
        queue.extend(sorted(internal-graph.keys()))
        external.update(calls-internal)
    return graph,sorted(external)


def module(graph,steps):
    names = {k:i for i,k in enumerate(sorted(graph))}
    out = ["import InnerReturns","namespace NiuePay.InnerReturns",
           "set_option maxRecDepth 8192","set_option maxHeartbeats 22000000"]
    def group(kind,ty,xs):
        keys = []
        for i in range(0,len(xs),32):
            key = kind+str(i//32)
            keys.append(key)
            out.append(f"def {key} : List {ty} := ["+",\n".join(xs[i:i+32])+"]")
        out.append(f"def {kind} : List {ty} := ["+",".join(keys)+"].flatten")
    group("closed","Body",["⟨false, "+str([names[v] for v in graph[k]])+"⟩" for k in names])
    def render(seq):
        return "["+",".join("."+z for z in seq)+"]"
    rows = {}
    for k,normal,pending in steps:
        mode = ".inr "+str(names[k]) if pending is None else ".inl "+render(pending)
        item = "⟨"+render(normal)+", "+mode+"⟩"
        rows.setdefault(item,len(rows))
    group("summaries","Exit",list(rows))
    out.extend(["theorem footprint : closed.all (valid closed.length) = true := by decide +kernel",
                "theorem indices : summaries.all (linked closed.length) = true := by decide +kernel",
                """theorem every {σ : Type} {runtime : Bool → Bool → Prop}
    (externalSafe : ∀ a b, runtime a b → b = a)
    (drop : σ → σ) (safe : ∀ s, drop s = s)
    (x : Exit) (member : x ∈ summaries) (pending : Bool) (s : σ)
    (runs : ∀ i, x.mode = .inr i → Run closed runtime i false pending) :
    resume drop x pending s = (pending, s) :=
  transfer externalSafe footprint drop safe x (List.all_eq_true.mp indices x member) pending s runs""",
                "#print axioms footprint","#print axioms indices","#print axioms every",
                "end NiuePay.InnerReturns",""])
    return "\n".join(out),len(rows)


def qualify(args):
    rs,_,files,model,spans = paths.decoder_corpus(args,target=False)
    loc = locations(files)
    roots,allsteps,stats = set(),[],Counter()
    throws,helpers,byname = {},Counter(),{}
    for k,decoder in rs.items():
        c = decoder.code
        steps,payloads,checked,count = check_sites(k,decoder.observed,c,Return(c),loc[k])
        throws[k] = payloads
        helpers.update(checked)
        stats["assertions"] += count
        stats.update(n for n,*_ in payloads)
        roots.update((identifiers(c)&spans.keys())-MAY_THROW-{x for x,_,_ in steps})
        byname[k] = steps
        allsteps.extend(steps)
    direct = {x for x,_,p in allsteps if p is None}
    graph,external = close(roots|direct,model,spans)
    onward = list(sorted(direct))
    reached = set()
    for fn in onward:
        if fn not in reached:
            reached.add(fn)
            onward.extend(graph[fn])
    unchecked = sum(p is None for x,_,p in allsteps)
    check((len(allsteps),unchecked,len(direct),len(reached),len(graph))==
          (11235,398,199,740,872),"terminal graph coverage")
    check(sum(helpers.values())==501 and stats["assertions"]==875 and
          sum(map(len,throws.values()))==6082,"early exit coverage")
    raw,sz = module(graph,allsteps)
    modules = {"InnerReturns":(proof.HERE/"InnerReturns.lean").read_text(),"ReturnRows":raw}
    tables = dict(throws=throws,paths=byname,graph=graph)
    report = dict(calls=len(allsteps),unchecked=unchecked,direct=len(direct),reached=len(reached),
                  support=len(graph),external=external,helpers=helpers,counts=stats,distinct=sz)
    return modules,tables,report


def main():
    p = proof.parser(__doc__)
    p.add_argument("--operands",type=Path,required=True)
    args = p.parse_args()
    modules,tables,report = qualify(args)
    print(report["counts"],report["helpers"],report["distinct"],flush=True)
    proof.seal(args,REPORT,modules,tables,report,
               "import ReturnRows\nopen NiuePay.InnerReturns",
               ["valid 2 ⟨true, []⟩ = true","valid 2 ⟨false, [2]⟩ = true",
                "linked 2 ⟨[], .inr 2⟩ = true",
                "resume (fun n : Nat => n) ⟨[], .inl []⟩ true 5 = (false, 5)"])


if __name__=="__main__":
    main()

