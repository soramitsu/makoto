"""Lexical control dependence of every multiply assigned decoder operand."""
from collections import defaultdict, namedtuple
import json
from pathlib import Path
import re

import execution_provenance as ep

check, encode = ep.check, ep.encode


# A decoder keeps both original texts for the independent exit and
# location checks. Only lexical path reconstruction uses the adapted pair.
Decoder = namedtuple("Decoder","body code fields source target observed generated")


def event_rows(mode,rows):
    from operand_proofs import run_checker, serialized
    rules = Path(__file__).with_name("inner_events")/"events.json"
    return json.loads(run_checker("reconciliation/inner_events",[mode],
                                  [serialized(rows),rules.read_bytes()]))


def observations(texts):
    marked = event_rows("mark",[normalize(text).splitlines() for text in texts])
    calls = [source_paths(text)["#calls"] for text in marked]
    tagged = event_rows("source",[[what for _,_,what in row] for row in calls])
    return [[((kind,value),row[i][0],row[i][1]) for i,kind,value in group]
            for row,group in zip(calls,tagged,strict=True)]


def observed_c(flow,rows=None):
    if rows is None:
        rows, = event_rows("generated",[flow.lines])
    return [((kind,value),flow.paths[i],i) for i,kind,value in rows]


def erased_arms(decoders):
    from operand_proofs import serialized, run_checker
    data = serialized([[k,d.observed] for k,d in decoders.items()])
    settings = (Path(__file__).parent/"inner_events/events.json").read_bytes()
    flags = json.loads(run_checker("reconciliation/decoder_exits",["flags"],[data,settings]))
    return dict(zip(decoders,flags,strict=True))


def aligned_events(k,decoder,flow,*,changed=False,erased=None):
    """Pair live source events with the C positions used to resolve predicates."""
    if erased is None:
        erased = erased_arms({k:decoder})[k]
    events = []
    for (event,path,n),dead in zip(decoder.observed,erased,strict=True):
        if dead:
            continue
        if k==ep.abi.INSERT and n==decoder.observed[-1][2]:
            check([z for z,_,side in path[-2:] if not side]==[("esize","128"),("esize","256")],
                  "erased fallback cases")
            path = path[:-2]
        events.append((event,path,n))
    generated = observed_c(flow,None if changed else decoder.generated)
    return list(zip(events,generated,strict=True))


def return_observation(code, *, transfers=False):
    from operand_proofs import run_checker, serialized
    mode = "transfers" if transfers else "earlier"
    batch = [expand(code).splitlines()]
    row, = json.loads(run_checker("reconciliation/decoder_exits",[mode],[serialized(batch)]))
    return row


def decoder_corpus(args,*,source=True,target=True,locations=None):
    import execution_dimensions as dims
    import operand_proofs as proof
    abi = ep.abi
    tree = args.packet/"inputs/new/arm-v9.4-a"
    files = {k:dims.read(tree/k,12<<20,h).decode()
             for k,h in abi.source.pin.arm(tree,"new")[0]["inputs"]}
    _,bodies = abi.source_syntax(files,locations=locations)
    shapes = abi.dec.read_source({k:files[k] for k in abi.source.INSTRUCTIONS})
    info,raw = dims.pinned(args.arm/"compiler/execution-formals",abi.REPORT)
    _,dispatch = dims.pinned(args.arm/"compiler/formals",abi.dec.REPORT)
    _,closed = dims.pinned(args.operands/"sites",proof.SITE_REPORT)
    sites = json.loads(raw["sites.json"])
    bindings = json.loads(dispatch["bindings.json"])
    order = json.loads(closed["labels.json"])
    model = dims.read(args.arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",512<<20,abi.dec.MODEL)
    spans = abi.census.index(model)
    rows,originals = [],{}
    for k,r in sites.items():
        name,actuals,body = bodies[k]
        shape = shapes[k]
        fields = dict(zip(map(abi.encode,shape.args),shape.slices,strict=True))
        code = model[spans[k]].decode()
        params,_ = abi.head(code,k)
        rows.append([k,r["target"],r["calls"],r["pruned"],name,actuals,
                     abi.dec.shape(shape.args),shape.pattern,list(fields),shape.slices,
                     bindings[k]["slices"],params,abi.CALL.findall(code),body,code])
        originals[k] = body,code,fields
    adapted = event_rows("corpus",[rows,order])
    del rows
    result = {}
    # Bound the size of the temporary C statement arrays independently
    # of the number of decoders. Line indices are local to each function.
    names = list(originals)
    check(len(adapted)==len(names),"missing adapted decoder")
    for i in range(0,len(names),128):
        keys = names[i:i+128]
        inputs = adapted[i:i+128]
        targets = [originals[k][1] if c is None else c for k,(_,_,c) in zip(keys,inputs,strict=True)]
        obs = observations([text for _,text,_ in inputs]) if source else [None]*len(keys)
        gen = event_rows("generated",[prepare(c).splitlines() for c in targets]) if target else [None]*len(keys)
        for k,(s,_,_),c,a,b in zip(keys,inputs,targets,obs,gen,strict=True):
            result[k] = Decoder(*originals[k],s,c,a,b)
    return result,info,files,model,spans


def normalize(s):
    s = s.replace("regs : {'regs, 'regs == 1. int('regs)} = 1;","regs : int = 1;")
    s = re.sub(r"\(match ([^{}]+) \{\s+(\[[^]]+\]) => true,\s+_ => false\s+\}\) : bool",
               r"pattern(\1, \2)",s)
    s = re.sub(r"\bthen\s+(\d+)\s+else\s+",r"then \1 else ",s)
    s = re.sub(r"(\blet \(__tup_0[^=]+=)\s+(.+)\s+in\b",r"\1 \2 in",s)
    s = re.sub(r"\bthen\s+\{\s*assert\(constraint\('esize in \{16, 32, 64\}\)\);\s+"
               r"(FP(?:PointFive|One|Two)\(0b0, esize\))\s+\}",r"then \1",s)
    s = re.sub(r"\belse\s+\{\s*assert\(constraint\('esize in \{16, 32, 64\}\)\);\s+"
               r"(FP(?:PointFive|One|Two)\(0b0, esize\))\s+\}",r"else \1",s)
    return re.sub(r"(?:\n +| )else\n +"," else ",s)


def source_paths(text):
    """Explode each conditional initializer, preserving order and else guards."""
    lines = [s.strip().removesuffix(";") for s in normalize(text).splitlines()]
    stack, path, out = [], (), defaultdict(list)
    def assign(name, rhs, path, n):
        if m := re.fullmatch("if (.+?) then (.+?) else (.+)",rhs):
            test,a,b = m.groups()
            assign(name,a,path+((test,n,True),),n)
            assign(name,b,path+((test,n,False),),n)
        else:
            out[name].append((path,n,rhs))
    for n,l in enumerate(lines):
        if l.startswith("if ") or l.startswith("} else if "):
            if l.startswith("}"):
                ty,outer,g = stack[-1]
                check(ty == "if","bad else if")
                path = path[:-1]+((g[0],g[1],False),)
                l = l[7:]
            else:
                stack.append(("if",path,None))
            test = re.fullmatch("if (.+) then \\{",l)
            check(test,"if cannot parse "+l)
            stack[-1] = ("if",stack[-1][1],(test[1],n))
            path += ((test[1],n,True),)
        elif l == "} else {":
            ty,_,g = stack[-1]
            check(ty == "if","bad else")
            path = path[:-1]+((g[0],g[1],False),)
        elif l in ("}", "},", "} else ()"):
            ty,path,_ = stack.pop()
        elif m := re.fullmatch(r"match (.+) \{",l):
            stack.append(("match",path,(m[1],n,[])))
        elif m := re.fullmatch(r"(.+) => (\{|\(\))",l):
            ty,outer,(expr,site,previous) = stack[-1]
            check(ty == "match","arm outside match")
            if m[2] == "{":
                stack.append(("case",outer,None))
                path = outer+tuple(((expr,p),site,False) for p in previous)
                if m[1] != "_":
                    path += (((expr,m[1]),site,True),)
            previous.append(m[1])
        elif l == "{":
            stack.append(("block",path,None))
        elif m := re.fullmatch(r"\((\w+), (\w+)\) = (.+)",l):
            for key in (m[1],m[2]):
                assign(key,m[3],path,n)
        elif m := ep.ASSIGN.fullmatch(l):
            k,r = m.groups()
            if not (k == r and l.startswith("let ")):
                assign(k,r,path,n)
        elif l.startswith("execute_"):
            out["#calls"].append((path,n,l))
        else:
            check(not l.endswith("{") and "=>" not in l,"unknown branch "+l)
    check(not stack,"unclosed source block")
    return out


def expand(text):
    """Place each C statement, label, and opening or closing brace on its own line."""
    text = re.sub(r"/\*[^*]*\*/","",text)
    # Preserve declaration and assignment ordering on the compiler's one-line branches.
    return "\n".join(line.strip() for l in text.splitlines()
                     for line in re.sub(r"([{};])",r"\1\n",l).splitlines() if line.strip())


def c_paths(lines):
    """Project the forward switch lowering, including every skipped case.

    Each match has its own block and one contiguous list of sibling case blocks.
    A failure edge jumps to the end of that case and success skips all later
    cases. The ordered skip tests accumulate only in the enclosing block.
    """
    stack, skipped, paths, path = [], (), {}, ()
    prev = None
    exits = {}
    remaining = {}
    for line in lines:
        if line.startswith("__label__ case_"):
            chain = re.findall(r"case_\d+",line)
            finish, = re.findall(r"finish_match_\d+",line)
            check(finish not in remaining,"duplicate match exit")
            remaining[finish] = chain
            for label in chain:
                check(label not in exits,"duplicate case declaration")
                exits[label] = finish
    for n,l in enumerate(lines):
        if l.endswith("{"):
            branch = None
            if m := re.fullmatch(r"if \((z\w+|have_exception)\) \{",l):
                branch = (m[1],n,True)
            elif l == "else {":
                check(prev and prev[2],"else without predicate")
                branch = (*prev[:2],False)
            else:
                check(l == "{","unrecognized block "+l)
            stack.append([path,branch,skipped,None,None])
            path += skipped+((branch,) if branch else ())
            skipped = ()
        elif l == "}":
            path,prev,skipped,failed,done = stack.pop()
            if done:
                label = remaining[done].pop(0)
                check(lines[n+1] == label+": ;" and exits[label] == done,
                      "invalid match exit "+label)
            if failed:
                dest,test = failed
                check(done and dest==label,"invalid skip to "+dest)
                skipped += ((*test[:2],False),)
        elif m := re.fullmatch(r"@unless (.+) (case_\d+)",l):
            test = (m[1],n,True)
            check(stack[-1][3] is None,"duplicate test")
            stack[-1][3] = (m[2],test)
            path += (test,)
        elif m := re.fullmatch(r"goto (finish_match_\d+);",l):
            check(stack and stack[-1][4] is None and lines[n+1]=="}","early match exit")
            stack[-1][4] = m[1]
        elif l.startswith("finish_match_"):
            check(not remaining.pop(l.removesuffix(": ;")),"missing case")
            skipped = ()
        elif "goto " in l:
            check(re.fullmatch(r"goto end_block_exception_\d+;",l),"unknown transfer "+l)
        paths[n] = path
    check(not stack and not remaining,"unclosed C block")
    return paths


def prepare(code):
    code = re.sub(r"if \(!\((z\w+)\)\) \{  goto (case_\d+);  \}",r"@unless \1 \2",code)
    code = re.sub(r"if \(\((z\w+) != (z\w+)\)\) goto (case_\d+);",r"@unless \2=\1 \3",code)
    return expand(code)



class Flow(ep.Target):
    def __init__(self,text,widths):
        super().__init__(prepare(text),widths)
        self.paths = c_paths(self.lines)
        self.splits = {}

    def read(self,raw,line,path):
        recur = lambda x:self.read(x,line,path)
        if raw == "zConditionPassed(UNIT)":
            return ("condition",)
        if m := re.fullmatch(r"eq_int\((z\w+), (z\w+)\)",raw):
            lhs = ep.unique_write(self,m[1],line,"COPY(sail_int)")
            protected = self.rows[lhs.operands]
            check(protected[0].line < lhs.line and protected[0].operands=="zinit_scale" and
                  len(protected)==3,"scale scrutinee")
            self.scale = lhs.operands
            return ("eq",("id","zscale"),recur(m[2]))
        if m := re.fullmatch(r"eq_z(MemOp|BranchType|Constraint)\((z\w+), (z\w+)\)",raw):
            return ("eq",recur(m[2]),recur(m[3]))
        if m := re.fullmatch(r"\((z\w+) < (INT64_C\(\d+\))\)",raw):
            return ("lt",recur(m[1]),recur(m[2]))
        if m := re.fullmatch(r"UINT64_C\(0x(\w+)\)",raw):
            if set(m[1])=={"0"}: return ("bits_zero",4*len(m[1]))
            return ("lit","0b"+format(int(m[1],16),f"0{len(m[1])*4}b"))
        if re.fullmatch(r"zb__\d+|zp\d+z3|zuz3\d+",raw) and raw in self.rows:
            return self.tree(raw,line,path)
        if m := re.fullmatch(r"zConstrainUnpredictable\((z\w+)\)",raw):
            return ("constraint",m[1])
        return super().read(raw,line,path)

    def pred(self,name,line):
        if "=" in name:
            left,right = name.split("=")
            return ("eq",("id",left),("id",right))
        return self.read(name,line,("guard",))

    def tree(self,key,line,trail=()):
        if key in trail:
            return super().tree(key,line,trail)
        rows = self.require_before(key,line)
        if len(rows) == 2:
            first,second = rows
            left,right = self.paths[first.line],self.paths[second.line]
            if (left and not left[-1][0].startswith("zgsz3") and left[-1][2] and right == left[:-1]+((*left[-1][:2],False),)
                and key.startswith(("zgsz3","zgaz3")) and
                (first.operands == "true" or second.operands == "false")):
                test,n,_ = left[-1]
                g = self.read(test,n,(*trail,key))
                if first.operands == "true":
                    return ("or",g,self.write(second,(*trail,key)))
                return ("and",g,self.write(first,(*trail,key)))
        term = super().tree(key,line,trail)
        if term == ("writes",("bool","true"),("bool","false")) and key.startswith(("zgsz3","zgaz3")):
            lo = self.paths[rows[0].line]
            hi = self.paths[rows[1].line]
            if lo and hi == lo[:-1]+((*lo[-1][:2],False),) and lo[-1][2]:
                return self.pred(*lo[-1][:2])
        if term[0] == "writes":
            pieces = []
            for r in rows:
                part = self.write(r,(*trail,key))
                if part[0] == "writes":
                    names = [v for v in re.findall(r"\bz\w+",r.operands)
                             if v in self.splits and self.splits[v][0] == part]
                    check(len(names) == 1,"ambiguous writes "+str(r))
                    pieces.extend(self.splits[names[0]][1])
                else:
                    pieces.append((self.paths[r.line],r.line,part))
            check(tuple(p[2] for p in pieces) == term[1:],"writer order changed")
            self.splits[key] = term,pieces
        return term

    def writers(self,x,y,i):
        limit = self.calls[i]
        while ep.ALIAS.fullmatch(y):
            stmt = ep.unique_write(self,y,limit,"=")
            y,limit = stmt.operands,stmt.line
        if y.startswith("zghz3") and len(self.rows[y])==1:
            y,limit = ep.cast(self,y,limit)
        if ep.ALIAS.fullmatch(y):
            limit = self.rows[y][0].line
            y = ep.base_name(y)
        result = self.tree(y,limit)
        check(result[0] == "writes","not multiple "+str(result))
        return self.splits[y]


def base(source,c,fields):
    sail = ep.Sail(source)
    target = Flow(c,{k:v[1] for k,v in fields.items()}|sail.widths)
    sail.paths = source_paths(source)
    return sail,target



def source_expr(term):
    if term[0] == "id":
        return ("id",encode(term[1]))
    return tuple(source_expr(x) if isinstance(x,tuple) else x for x in term)


def as_bits(pattern):
    if pattern.startswith("0b"):
        return pattern[2:]
    if pattern.startswith("["):
        return "".join({"bitzero":"0","bitone":"1","_":"_"}[bit]
                       for bit in pattern[1:-1].split(", "))
    return None


def matches(expr,pattern):
    term = source_expr(ep.parse_sail(expr))
    bits = as_bits(pattern)
    if not bits or "_" not in bits:
        return ("eq",term,source_expr(ep.parse_sail(pattern)))
    pieces = []
    for m in re.finditer("[01]+",bits):
        hi = ("lit",str(len(bits)-m.start()-1))
        lo = ("lit",str(len(bits)-m.end()))
        pieces.append(("eq",("slice",term,hi,lo),source_expr(ep.parse_sail("0b"+m[0]))))
    result = pieces.pop(0)
    for piece in pieces:
        result = ("and",result,piece)
    return result


def pred(term):
    if isinstance(term,tuple):
        return matches(*term)
    if term == "ConditionPassed()":
        return ("condition",)
    if m := re.fullmatch(r"pattern\((\w+), (.+)\)",term):
        return matches(*m.groups())
    if " < " in term:
        a,b = term.split(" < ")
        return ("lt",source_expr(ep.parse_sail(a)),source_expr(ep.parse_sail(b)))
    return source_expr(ep.parse_sail(term))


def source_constraint(sail,line):
    at = [r for _,n,r in sail.paths["c"] if n < line][-1]
    m = re.fullmatch(r"ConstrainUnpredictable\((\w+)\)",at)
    check(m,"unexpected source constraint")
    return ("constraint",encode(m[1]))


def c_constraint(c,key,line):
    at = [r for r in c.rows[key] if r.line < line][-1]
    check(at.operation == "=","not a constraint assignment")
    val = c.read(at.operands,at.line,("guard",))
    check(val[0]=="constraint","unexpected C constraint")
    return val


def norm(t):
    if t[0] == "bits_zero":
        return ("lit","0b"+"0"*t[1])
    return tuple(norm(z) if isinstance(z,tuple) else z for z in t)


def pair(sail,c,source,target):
    (q,ln,pol),(r,line,other) = source,target
    check(pol==other,"opposite guards")
    a,b = pred(q),c.pred(r,line)
    if isinstance(q,tuple) and q[0]=="c":
        a = ("eq",source_constraint(sail,ln),a[2])
        check(b[1][0]=="id","expected constraint name")
        b = ("eq",c_constraint(c,b[1][1],line),b[2])
    return norm(a),norm(b)



def compact(p):
    """A final unguarded case is sound only if its pattern covers the residue."""
    bits = [as_bits(test) for test in p]
    size = len(bits[-1])
    check(0 < size <= 8 and all(len(b)==size for b in bits),"pattern range")
    tests = tuple((int(b.replace("1","0").translate(str.maketrans("0_","10")),2),
                   int(b.replace("_","0"),2)) for b in bits)
    check(all(any(i & mask == value for mask,value in tests)
              for i in range(1<<size)),"incomplete match")
    return size,tests


def paired_path(sail,c,sc,cc):
    """Return the common tests and full records of every erased test."""
    actual = []
    erased = []
    for q,n,truth in sc:
        if q=="HaveFP16Ext()" and truth:
            erased.append(("fp16",))
            continue
        if isinstance(q,tuple) and truth and len(sc)-len(erased) > len(cc):
            prior = [k[1] for k,m,v in actual if m==n and not v and isinstance(k,tuple)
                     and k[0]==q[0]]
            if prior and n in [m for _,m,_ in actual]:
                size,tests = compact(prior+[q[1]])
                width = c.bits(source_expr(ep.parse_sail(q[0])))
                check(width==size,"match width")
                erased.append(("final",size,tests))
                continue
        actual.append((q,n,truth))
    result = []
    for left,right in zip(actual,cc,strict=True):
        a,b = pair(sail,c,left,right)
        check(a==b,"guard mismatch "+str((a,b)))
        result.append((a,left[2],left[1],right[1]))
    return tuple(result),tuple(erased)


def project(sail,target,x,y,call):
    """Reconcile the lexical assignments of one live argument or local."""
    source = sail.expression(x)
    actual,writers = target.writers(x,y,call)
    ep.match(sail,source,actual,(x,))
    out = []
    for (sg,sl,_),(cg,cl,value),expr in zip(sail.paths[x],writers,source[1:],strict=True):
        path,proof = paired_path(sail,target,sg,cg)
        out.append((path,sl,cl,source_expr(expr),value,proof))
    return tuple(out)
