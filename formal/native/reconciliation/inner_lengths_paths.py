"""Paired lexical and control-flow readers for multi-call decoder selectors."""
from collections import Counter
import re
from execution_dimensions import abi, check
import execution_writes_paths as paths

LEVEL = {"VL":"unit","SVL":"unit","esize":"assert","fltsize":"assert","idxdsize":"assert"}
HEADER = re.compile(r"match (VL|SVL|esize|fltsize|idxdsize) \{")
TOKEN = re.compile(r"(z\w+) = (z\w+);")


def source(text):
    """Read the terminal nested source match including its source-only alternatives."""
    lines = [l.strip().removesuffix(";") for l in text.strip().splitlines()]
    start = next(n for n,l in enumerate(lines) if HEADER.fullmatch(l))
    counter = 0
    calls = []
    asserts = []

    def read(i):
        nonlocal counter
        key = HEADER.fullmatch(lines[i])[1]
        origin = i
        i += 1
        arms = []
        while m := re.fullmatch(r"(\d+) => \{",lines[i]):
            value = int(m[1])
            check(str(value)==m[1],"noncanonical selector")
            i += 1
            if HEADER.fullmatch(lines[i]):
                sub,i = read(i)
            else:
                while lines[i].startswith("assert(constraint("):
                    asserts.append([counter,i,lines[i]])
                    i += 1
                check(lines[i].startswith("execute_") and lines[i].endswith(")"),
                      "unknown source call")
                sub = counter
                counter += 1
                calls.append(i)
                i += 1
            check(lines[i]=="},","arm terminator")
            i += 1
            arms.append([value,sub])
        if lines[i]=="_ => ()":
            default = "unit"
            i += 1
        else:
            check(lines[i:i+3]==["_ => {","assert(false)","}"],"unknown source default")
            default = "assert"
            i += 3
        check(arms and lines[i]=="}" and LEVEL[key]==default,"wrong source fallback")
        return dict(key=key,arms=arms,default=default,at=origin),i+1

    tree,end = read(start)
    gated = lines[0]=="if ConditionPassed() then {"
    check(lines[end:]==(["}","()"] if gated else []),"trailing source transfer")
    check(sum("execute_" in l for l in lines)==counter,"outside source call")
    return tree,calls,asserts,gated


def reduced(code):
    """The optimizer leaves two label declarations and adjacent empty labels."""
    parts = paths.prepare(code).splitlines()
    labels, = [re.findall(r"case_\d+",l) for l in parts
               if l.startswith("__label__") and l.count("case_")==7]
    triple = [parts.index(l+": ;") for l in labels[3:6]]
    check(triple==list(range(triple[0],triple[0]+3)),"unexpected pruned arms")
    for name in labels[4:6]:
        check(len(re.findall(r"\b"+name+r"\b",code))==2 and name+", " in code,
              "incoming transfer to pruned arm")
        code = code.replace(name+", ","").replace(name+": ;","")
    return code,labels[4:6]


class Decoder:
    def __init__(self,code,pruned=False):
        self.pruned = []
        if pruned:
            code,self.pruned = reduced(code)
        self.code = code
        self.lines = lines = paths.prepare(code).splitlines()
        self.paths = paths.c_paths(lines)
        self.calls = [i for i,l in enumerate(lines) if "zexecute_" in l]
        self.at = {line[:-3]:i for i,line in enumerate(lines)
                   if re.fullmatch(r"(?:case|finish_match|end_block_exception)_\d+: ;",line)}
        self.group = {}
        self.inputs = {}
        self.tests = {}
        self.effects = []
        self.exceptions = []
        self.fallbacks = []
        self.end = lines[-3].removesuffix(": ;")
        check(re.fullmatch(r"end_block_exception_\d+",self.end) and
              lines[-2:]==["return UNIT;","}"],"wrong exceptional exit")
        for i,l in enumerate(lines):
            if l.startswith("__label__ case_"):
                cases = re.findall(r"case_\d+",l)
                finish, = re.findall(r"finish_match_\d+",l)
                for k in cases:
                    self.group[k] = finish,cases
        self.first = min(i for key,i,v in self.paths[self.calls[0]] if lines[i].startswith("@unless "))
        self.gated = False
        for key,i,v in self.paths[self.calls[0]]:
            if not lines[i].startswith("@unless "):
                check(v and not self.gated and lines[i-2]==key+" = zConditionPassed(UNIT);",
                      "unexpected enclosing branch")
                self.gated = True
        self.expected = {}

    def test(self,n):
        """The actual integer read, comparison literal and failure label."""
        l = self.lines
        branch = re.fullmatch(r"@unless (z\w+) (case_\d+)",l[n])
        check(branch,"missing forward comparison")
        test,label = branch.groups()
        copy = TOKEN.fullmatch(l[n-3])
        check(copy,"missing matched integer copy")
        var,inp = copy.groups()
        check(l[n-4]=="int64_t "+var+";" and l[n-2]=="bool "+test+";","test type")
        cmp = re.fullmatch(test+r" = \("+var+r" == INT64_C\((\d+)\)\);",l[n-1])
        check(cmp,"wrong selector comparison")
        key = paths.ep.base_name(inp)[1:].replace("zz","z")
        check(key in LEVEL and inp==self.inputs.setdefault(key,inp),"different selector binding")
        self.tests[n] = key,int(cmp[1]),test,label
        return key,int(cmp[1]),test,label

    def branch(self,first):
        l = self.lines
        key,_,_,label = self.test(first)
        finish,cases = self.group[label]
        check(label==cases[0] and len(cases)>1,"not first case")
        arms = []
        records = []
        outputs = set()
        n = first
        for ordinal,dest in enumerate(cases[:-1]):
            x,value,flag,skip = self.test(n)
            check(skip==dest and key==x,"mixed scrutinee or destination")
            end = self.at[dest]
            check(l[end-2:end]==["goto "+finish+";","}"] and n<end-2,"broken success transfer")
            children = [i for i in self.calls if n<i<end]
            if len(children)==1:
                i, = children
                index = self.calls.index(i)
                check(re.fullmatch(r"z\w+ = zexecute_\w+\(.*\);",l[i]),"execution result")
                outputs.add(l[i].split()[0])
                sub = index
                check(l[i+1:end-2]==["if (have_exception) {","goto "+self.end+";","}","}"],
                      "wrong pending transfer")
                self.exceptions.append((index,i+2,self.end))
                self.expected[index] = self.paths[i]
                head = l[n+1:i]
                check(all(not any(s in t for s in ("goto ","@unless ","return ","have_exception",
                      "zexecute_","sail_match_failure","__label__")) for t in head),
                      "unaccounted arm transfer")
                self.effects.extend((index,n+1+j) for j,s in enumerate(head) if "sail_assert(" in s)
            else:
                check(len(children)>1,"missing arm")
                inner = self.paths[children[0]][-1][1]
                check(n<inner and l[n+1:inner-4] in (["{"],[l[n+1],"{"]) and
                      (inner==n+6 or re.fullmatch(r"unit z\w+;",l[n+1])),"nested prelude")
                sub,after,unit = self.branch(inner)
                suffix = l[after:end-2]
                if suffix:
                    copy = TOKEN.fullmatch(suffix[0])
                    check(len(suffix)==1 and copy and copy[2]==unit,"nested result copy")
                    unit = copy[1]
                outputs.add(unit)
            records.append([n,skip,end])
            arms.append([value,sub])
            if ordinal+1<len(cases)-1:
                check(l[end+1]=="{","missing sibling arm")
                a = end+2
                n = a+4+int(l[a].startswith("__label__ case_"))
        start = self.at[cases[-2]]+1
        end = self.at[finish]
        unit, = outputs
        check(l[start]=="{" and l[start+2:end+1]==[
            "goto "+finish+";","}",cases[-1]+": ;",finish+": ;"],"broken default edge")
        if l[start+1]==unit+" = UNIT;":
            default = "unit"
        else:
            check(re.fullmatch(unit+r' = sail_assert\(false, "src/[\w.]+:[\d.-]+"\);',l[start+1]),
                  "unexpected default")
            default = "assert"
        self.fallbacks.append([key,start+1,default,finish,end])
        return dict(key=key,arms=arms,default=default,at=first,edges=records),end+1,unit

    def continuation(self,start,unit):
        """Follow all joins to return, including jumps over impossible match failures."""
        l = self.lines
        n = start
        skipped = []
        while n<len(l)-3:
            if m := re.fullmatch(r"goto (finish_match_\d+);",l[n]):
                target = self.at[m[1]]
                check(target>n and l[n+1]=="}","backward or malformed return path")
                skipped.extend(i for i in range(n+1,target) if "sail_match_failure(" in l[i])
                n = target+1
                continue
            if m := re.fullmatch(r"(z\w+) = (UNIT|z\w+);",l[n]):
                check(m[2] in ("UNIT",unit),"wrong return cell")
                unit = m[1]
            elif l[n]=="else {":
                check(self.gated and l[n+1:n+3]==[unit+" = UNIT;","}"],"other gate branch")
                n += 2
            elif l[n].startswith("return "):
                check(l[n]=="return "+unit+";" and n==len(l)-4,"wrong normal exit")
                return skipped
            else:
                check(l[n]=="}" or re.fullmatch(r"end_function_\d+: ;",l[n]),"unexpected tail "+l[n])
            n += 1
        raise ValueError("absent normal return")

    def read(self):
        tree,end,unit = self.branch(self.first)
        self.skipped = self.continuation(end,unit)
        check(len(self.expected)==len(self.calls)==len(self.exceptions),"C call count")
        return tree


def shape(tree):
    return (tree["key"],tree["default"],tuple((lit,shape(child) if isinstance(child,dict) else child)
                                               for lit,child in tree["arms"]))


def routes(tree,base=()):
    rejected = []
    for literal,child in tree["arms"]:
        test = (tree["key"],literal)
        live = base+tuple(rejected)+((*test,True),)
        if isinstance(child,int):
            yield child,live
        else:
            yield from routes(child,live)
        rejected.append((*test,False))


def verify_routes(text,rd,left,right,gated,calls):
    source_calls = paths.source_paths(text)["#calls"]
    trail = {}
    for index,terms in routes(left):
        assert_path = source_calls[index][0]
        observed = []
        if gated:
            flag,_,yes = assert_path[0]
            check(flag=="ConditionPassed()" and yes,"source execution gate")
            assert_path = assert_path[1:]
        for (key,lit),n,truth in assert_path:
            observed.append((key,int(lit),truth))
        check(tuple(observed)==terms,"source arm precedence")
        trail[index] = terms
    for index,terms in routes(right):
        assert_path = rd.expected[index]
        if gated:
            key,i,yes = assert_path[0]
            check(yes and rd.lines[i-2]==key+" = zConditionPassed(UNIT);","C execution gate")
            assert_path = assert_path[1:]
        actual = tuple((*rd.tests[n][:2],truth) for _,n,truth in assert_path)
        check(actual==terms==trail[index],"different branch paths")
    check(len(calls)==len(trail)==len(source_calls) and gated==rd.gated,"enclosing scope")
    return [trail[i] for i in range(len(calls))]


def read_length(text,rd,name):
    check(text.strip().splitlines()[0]=="let '"+name+" = Current"+name+"_read();",
          "source length read")
    key = rd.inputs[name]
    check(key=="z"+name and name in ("VL","SVL"),"length binding")
    raw = "zCurrent"+name+"_read(UNIT);"
    at, = [i for i,s in enumerate(rd.lines) if raw in s]
    out, = [i for i,l in enumerate(rd.lines) if l.startswith(key+" = ")]
    tmp = rd.lines[at].split(" ")[0]
    check(not rd.paths[at] and not rd.paths[out] and out==at+4 and out<rd.first
          and rd.lines[at-1:at+1]==["int64_t "+tmp+";",tmp+" = "+raw]
          and rd.lines[out-1:out+1]==["int64_t "+key+";",key+" = "+tmp+";"]
          and rd.lines[at+1]=="{" and rd.lines[at+2].startswith("__label__ case_")
          and rd.code.count(raw)==1 and not any("&"+key in s for s in rd.lines),
          "wrong selector length reader")
    return [name,at,out]


def size_trace(text,rd,key,fields,at):
    import execution_writes_values as val
    import operand_proofs as proof
    ctx = val.Context(text,rd.code,fields,{})
    name = abi.encode(key)
    consumed = rd.inputs[key]
    check(paths.ep.base_name(consumed)==name,"wrong size alias")
    assignments = ctx.entries(key,name,0)
    shadow, = ctx.c.rows[consumed]
    check(shadow.operation=="=" and shadow.operands==name and
          assignments[-1][2]<shadow.line<rd.first and assignments[-1][1]<at and
          len(ctx.sail.copies[key])==1,"invalid size copy")
    check(not any("&"+name in l for l in rd.lines),"aliased integer")
    (trace,needs), = proof.projected([(ctx.project(key,name,0),("integer",))])
    check(not needs and trace[0]==rd.gated,"unexpected helper in size")
    return trace,dict(alias=consumed,copy=shadow.line,
                      writes=[(n,m,erased) for _,n,m,_,_,erased in assignments])


def insert_keys(text,rd,fields):
    import execution_writes_values as val
    import operand_proofs as proof
    check(fields["zimm4"]==[11,4] and fields["zimm5"]==[16,5],"insert fields")
    _,_,evidence = proof.scalar_guard("imm5",text,rd.code)
    ctx = val.Context(text,rd.code,fields,{})
    check(ctx.sail.expression("size")==("lowest",("id","imm5")) and
          ctx.sail.expression("esize")==("shl",("lit","8"),("id","size")),
          "source insert size")
    bound = ctx.c.tree("zesizze",rd.first)
    check(bound==("shl",("lit","8"),("lowest",("id","zimm5"))),"C insert shift")
    idx = ctx.project("idxdsize","zidxdsizze",0)
    bit = ("eq",("slice",3,1,("field",11,4)),("bits",1,1))
    check(idx==((bit,("num",128)),(("eq",bit,("num",0)),("num",64))) and
          rd.inputs=={"esize":"zesizze","idxdsize":"zidxdsizze"},"insert index choices")
    return dict(guard=evidence,idxdsize=idx,esize=bound)


def read(text,code,fields,pruned):
    left,calls,asserts,gated = source(text)
    rd = Decoder(code,bool(pruned))
    right = rd.read()
    trails = verify_routes(text,rd,left,right,gated,calls)
    name = left["key"]
    tags = {k for trail in trails for k,n,v in trail}
    check(tags==set(rd.inputs),"different selector variables")
    check([i for i,n,raw in asserts]==[i for i,n in rd.effects],"assertion arm mismatch")
    length = None
    for key in ("VL","SVL"):
        if key in tags:
            check(not length,"two length reads")
            length = read_length(text,rd,key)
    check(len(pruned)==len(calls)-len(rd.calls),"source-only call count")
    trace,origin = None,None
    if pruned:
        key,default,branches = shape(left)
        check(key=="esize" and default=="assert" and len(branches)==6 and
              [n for n,_ in branches]==[8,16,32,64,128,256] and
              (key,default,branches[:4])==shape(right) and
              all(t[0]=="idxdsize" and t[1]=="assert" and
                  t[2]==((64,2*i),(128,2*i+1)) for i,(_,t) in enumerate(branches)),
              "unexpected call pruning")
        origin = insert_keys(text,rd,fields)
        mode = "insert"
    else:
        check(shape(left)==shape(right),"different decision tree")
        if name in ("VL","SVL"):
            check(tags=={name} and not gated,"unexpected length nesting")
            mode = name
        else:
            check(name in ("esize","fltsize") and tags in ({name},{name,"VL"}),
                  "unexpected size nesting")
            trace,origin = size_trace(text,rd,name,fields,left["at"])
            mode = "joined" if length else "size"
    record = dict(mode=mode,source=left,emitted=right,length=length,origin=origin,
                  source_calls=calls,c_calls=rd.calls,guards=trails,gated=gated,
                  pruned_labels=rd.pruned,source_assertions=asserts,c_assertions=rd.effects,
                  transfers=rd.exceptions,fallbacks=rd.fallbacks,skipped=rd.skipped)
    return record,trace
