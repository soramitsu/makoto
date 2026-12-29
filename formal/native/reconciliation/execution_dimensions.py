#!/usr/bin/env python3
"""Check the length guards and complete ordered SME calls with dimension arguments."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import execution_operands as parent
import execution_formals as abi
from top_reader import ControlReader, flatten

check, encode, read = abi.check, abi.encode, abi.source.pin.read
HERE = Path(__file__).resolve().parent
SME = "src/instrs64_sme.sail"
REPORT = "48cdaf4ba31a0f5271909aa78d42c40518bebce9176c88a083d6ca651395c95d"


def pinned(root, report):
    data = json.loads(read(root/"report.json", 1 << 20, report))
    return data, {k:read(root/k, 16 << 20, pin) for k,pin in data["files"].items()}


def open_positions(arm,root):
    """Return the remaining argument rows with their operand family in the last column."""
    from operand_proofs import run_checker, serialized
    sig,source = pinned(arm/"compiler/execution-formals",abi.REPORT)
    ops,proof = pinned(root/"execution-operands",parent.REPORT)
    dim,supplement = pinned(root/"execution-dimensions",REPORT)
    identities = serialized([abi.dec.MODEL,abi.REPORT,parent.REPORT,sig,ops,dim])
    raw = run_checker("reconciliation/operand_inventory",[],[
        identities,source["sites.json"],proof["positions.json"],
        proof["named.json"],proof["anonymous.json"],supplement["dimensions.json"]])
    return list(map(tuple,json.loads(raw)))


def sail(body, target, calls, fields, args, domains, dims):
    """Read the entire source guard and five alternatives, independently of C."""
    lines = [x.strip() for x in body.strip().splitlines()]
    length, dimension, *rest = [a.source for a in args]
    feature = re.fullmatch(r"if not_bool\((HaveSME\w*)\(\)\) then \{",lines[1])
    check(length in ("VL","SVL") and lines[0] == f"let '{length} = Current{length}_read();"
          and feature and lines[2:4] == ["throw(Error_Undefined())","};"],"Sail feature guard")
    bound = {}
    start = lines.index("match "+length+" {")
    for line in lines[4:start]:
        if m := re.fullmatch(r"let '(\w+) = UInt\((\w+)\);",line):
            abi.insert(bound,m[1],["unsigned",m[2],*fields[m[2]]])
        elif m := re.fullmatch(r"let 'esize = (16|32|64);",line):
            abi.insert(bound,"esize",["local_literal",int(m[1])])
        elif m := re.fullmatch(r"let (\w+) : bool = (true|false);",line):
            abi.insert(bound,m[1],["boolVal",m[2]])
        else:
            check(line == "let mask : bits(8) = imm8;" and fields["imm8"][1] == 8,"Sail let")
            abi.insert(bound,"mask",["bits","imm8",*fields["imm8"]])
    check(set(rest) == bound.keys() and domains[length] == abi.LENGTHS and len(dims) == 1,
          "Sail dimension formals")
    v,e = dims[dimension]
    check(v == length and args[0].abi == args[1].abi == "int64_t","dimension type")
    size_arg = e.lstrip("'")
    if size_arg == "esize":
        size = bound["esize"][1]
        check(domains["esize"] == (size,) and args[2+rest.index("esize")].abi == "int64_t",
              "different typed size")
    else:
        size = int(size_arg)
        check("esize" not in bound,"ambiguous literal")
    expected = []
    for n,(xs,ys,labels) in zip(abi.LENGTHS,calls,strict=True):
        term = f"DIV({n}, {size_arg}) * DIV({n}, {size_arg}) * {size_arg}"
        check(xs == [str(n),term,*rest],"Sail argument order")
        expected.extend([f"{n} => {{",target+"("+", ".join(xs)+")","},"])
    check(lines[start+1:] == expected + ["_ => ()","}"],"Sail length selection")
    return length,feature[1],size,bound,rest


def var(name):
    return ("var",name)


def call(fn,*args):
    return ("call",fn,args)


def lit(n,kind="INT64_C"):
    return call(kind,("lit",str(n)))


def put(name,rhs):
    return ("assign",name,rhs,False)


def decl(name,ty):
    return ("declare",name,ty)


UNIT = var("UNIT")


def gates(ops,length,feature,line):
    """Reject a skipped read or a throw that can fall through into the decoder."""
    out,vl,_,v,_,test,flag,_,_,dummy,_,ex = [op[1] for op in ops[:12]]
    ref = ("ref",ex)
    check(v == encode(length) and ops[:22] == (
        decl(out,"unit"),decl(vl,"int64_t"),put(vl,call("zCurrent"+length+"_read",UNIT)),
        decl(v,"int64_t"),put(v,var(vl)),decl(test,"bool"),decl(flag,"bool"),
        put(flag,call(encode(feature),UNIT)),put(test,call("not",var(flag))),
        decl(dummy,"unit"),("test",var(test),21),decl(ex,"struct:zexception"),
        ("eval",call("CREATE:zexception",ref)),("eval",call("zError_Undefined",ref,UNIT)),
        ("eval",call("COPY:zexception",var("current_exception"),var(ex))),
        put("have_exception",var("true")),("eval",call("COPY:sail_string",var("throw_location"),
            ("string",f'"{SME}:{line}.8-{line}.32"'))),
        ("eval",call("KILL:zexception",ref)),("jump",len(ops)-1),
        ("eval",call("KILL:zexception",ref)),("jump",22),put(dummy,UNIT))
        and ops[-1] == ("return",UNIT),"wrong C length or feature gate")


def bindings(ops,bound,scratch):
    """Read each live operand before the first length test, including widths."""
    stmts = [op for op in ops if op[0] != "declare" or op[2] != "unit"]
    i = 0
    slots = {}
    for x,info in bound.items():
        slot = encode(x)
        kind,value = info[:2]
        if kind == "unsigned":
            tmp = stmts[i][1]
            a,b = (stmts[i+j][1][2][0] for j in (1,3))
            check(a[0] == b[0] == "ref" and scratch[a[1]] == "lbits"
                  and scratch[b[1]] == "sail_int","wrong numeric scratch")
            check(stmts[i:i+8] == [decl(tmp,"int64_t"),
                ("eval",call("RECREATE:lbits",a)),
                ("eval",call("CONVERT_OF:lbits:fbits",a,var(encode(value)),
                             lit(info[3],"UINT64_C"),var("true"))),
                ("eval",call("RECREATE:sail_int",b)),
                ("eval",call("sail_unsigned",b,var(a[1]))),
                put(tmp,call("CONVERT_OF:mach_int:sail_int",var(b[1]))),
                decl(slot,"int64_t"),put(slot,var(tmp))],"changed unsigned expression")
            i += 8
            slots[x] = [kind,*info[2:]]
        else:
            if kind == "local_literal":
                ty,rhs = "int64_t",lit(value)
            elif kind == "bits":
                ty,rhs = "uint64_t",var(encode(value))
            else:
                check(kind == "boolVal","wrong local class")
                ty,rhs = "bool",var(value)
            check(stmts[i:i+2] == [decl(slot,ty),put(slot,rhs)],"wrong immediate binding")
            i += 2
            slots[x] = [kind,*info[2:]] if kind == "bits" else info
    check(i == len(stmts),"unmodeled binding")
    return slots


def epilogue(ops,start,out):
    """All ordinary and wildcard returns go through unit copies to the exit."""
    check(ops[start:start+2] == (put(out,UNIT),("jump",start+2)),"bad wildcard")
    i = start+2
    while i < len(ops)-2:
        if ops[i][0] == "assign":
            check(ops[i] == put(ops[i][1],var(out)),"non-unit result")
            out = ops[i][1]
            i += 1
        check(ops[i] == ("jump",i+2) and ops[i+1][0] == "eval"
              and ops[i+1][1][:2] == ("call","sail_match_failure"),"bad return edge")
        i += 2
    check(i == len(ops)-2 and ops[i] == ("return",var(out)),"wrong return")


def decoder(key,text,scratch,fields,source,sites,shapes,line):
    length,feature,size,bound,rest = source
    target = sites["target"]
    calls = sites["calls"]
    r = ControlReader(text,True)
    result,name,params = r.c_head()
    check((result,name,params) == ("unit",key,tuple(("uint64_t",encode(x)) for x in fields)),
          "changed entry")
    ops = flatten(r.block())
    locals_ = [o[1] for o in ops if o[0] == "declare"]
    check(r.peek() == "<end>" and len(set(locals_)) == len(locals_)
          and not set(locals_).intersection(map(encode,fields)),"repeated local")
    gates(ops,length,feature,line)
    i = next(j for j,o in enumerate(ops) if j>21 and o[0]=="test")-4
    slots = bindings(ops[22:i],bound,scratch)
    tail = [slots[x] for x in rest]
    raw_calls = list(abi.CALL.finditer(text))
    terms = []
    dynamic = "esize" in bound
    stride = 44 if dynamic else 12
    default = i+5*stride
    out = raw_calls[0][1]
    for n,record,m,shape in zip(abi.LENGTHS,calls,raw_calls,shapes,strict=True):
        xs,ys,labels = record
        check(shape == [["integer_literal",n],["other"],*tail],"changed parent values")
        check(m[1] == out and m[2] == target and m[3].split(", ") == ys
              and ys[0] == f"INT64_C({n})" and ys[2:] == list(map(encode,rest)),
              "wrong C call")
        a,t = ops[i][1],ops[i+2][1]
        check(ops[i:i+7] == (decl(a,"int64_t"),put(a,var(encode(length))),decl(t,"bool"),
              put(t,("==",var(a),lit(n))),("test",("not",var(t)),i+7),
              ("jump",i+stride),("jump",i+7)),"length guard or edge")
        if dynamic:
            check(labels[1] == "dimension_temp" and ops[i+7] == decl(ys[1],"int64_t"),
                  "wrong dynamic dimension")
            begin = text.rindex("int64_t "+ys[1]+";",0,m.start())
            abi.dimension_block(text[begin:m.start()],ys[0],encode("esize"),ys[1],scratch)
            rhs,folded = var(ys[1]),None
        else:
            folded = (n//size)**2*size
            check(labels[1] == "dimension_literal" and ys[1] == f"INT64_C({folded})",
                  "wrong folded dimension")
            rhs = lit(folded)
        terms.append([n,folded])
        i += stride
        check(ops[i-5:i] == (put(out,call(target,lit(n),rhs,*map(var,ys[2:]))),
              ("test",var("have_exception"),i-1),("jump",len(ops)-1),
              ("jump",i-1),("jump",default+2)),"wrong call edge")
    epilogue(ops,i,out)
    return dict(length=length,feature=feature,size=size,target=target,arms=terms,tail=tail,
                instructions=len(ops),size_slot=2+rest.index("esize") if dynamic else None)


def runtime(packet,prelude):
    check("type is_VL('vl : Int) -> Bool = ('vl in {128, 256, 512, 1024, 2048})" in prelude and
          'c: "ediv_int",\n  coq: "ZEuclid.div",\n  lean: "Int.ediv"' in prelude and
          "overload DIV = {ediv_nat, fdiv_int}" in prelude,"changed division type")
    with TemporaryDirectory() as tmp:
        lib = Path(tmp)/"lib"
        parent.values.release.stage_library(packet/"inputs/releases/sail-0.19.tbz",lib)
        source = read(lib/"sail.c",2 << 20,parent.values.C_HASH).decode()
    check("if (mpz_sgn(op2) >= 0) {\n    mpz_fdiv_q(*rop, op1, op2);" in source
          and "void mult_int(sail_int *rop, const sail_int op1, const sail_int op2)\n"
              "{\n  mpz_mul(*rop, op1, op2);\n}" in source,"changed arithmetic")


def extract(packet,arm,operands):
    _,base = pinned(arm/"compiler/execution-formals",abi.REPORT)
    sites = json.loads(base["sites.json"])
    report,values = pinned(operands,parent.REPORT)
    check(report["signatures"] == abi.REPORT and report["model"] == abi.dec.MODEL and
          values["ExecutionOperands.lean"] == (HERE/"ExecutionOperands.lean").read_bytes(),
          "changed operand input")
    retained = json.loads(values["positions.json"])
    root = packet/"inputs/new/arm-v9.4-a"
    inputs = dict(abi.source.pin.arm(root,"new")[0]["inputs"])
    files = {k:read(root/k,12 << 20,inputs[k]).decode() for k in abi.source.INSTRUCTIONS}
    runtime(packet,read(root/"src/prelude.sail",2 << 20,inputs["src/prelude.sail"]).decode())
    selectors = abi.dec.read_source(files)
    definitions,callers = abi.source_syntax(files)
    model = read(arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",512 << 20,abi.dec.MODEL)
    spans = abi.census.index(model)
    prototypes = {m[1].decode():m.end() for m in abi.PROTOTYPE.finditer(model)}
    rows,examples = {},{}
    for key,site in sites.items():
        if not any(c.startswith("dimension_") for _,_,labels in site["calls"] for c in labels):
            continue
        target,xs,body = callers[key]
        d = definitions[target]
        check(target == site["target"] and d.file == SME and xs == [c[0] for c in site["calls"]]
              and not site["pruned"],"different Sail calls")
        entry = selectors[key]
        check(entry.pattern == abi.dec.shape(entry.args),"Sail entry")
        fields = dict(zip(entry.args,entry.slices,strict=True))
        signature = abi.parse_sail(d)
        s = (body,d.name,site["calls"],fields,*signature)
        source = sail(*s)
        start = files[SME].index("function "+key[1:]+" ")
        line = files[SME].count("\n",0,start)+4
        block = model[prototypes[key]:spans[key].start].decode()
        scratch = {name:typ for typ,name in abi.SCRATCH.findall(block)}
        text = model[spans[key]].decode()
        ids = retained["calls"][key]
        shapes = [retained["rows"][idx] for idx in ids]
        c = (key,text,scratch,fields,source,site,shapes,line)
        row = decoder(*c)
        mode = "literal" if row["size_slot"] is None else "computed"
        examples.setdefault(mode,(s,c))
        rows[key] = dict(**row,parent_shapes=ids)
    check(len(rows) == 39 and sum(r["size_slot"] is not None for r in rows.values()) == 33
          and len({r["target"] for r in rows.values()}) == 39,"coverage changed")
    return rows, examples


def term(slot):
    tag,*data = slot
    if tag == "boolVal":
        return ".boolVal "+data[0]
    if tag == "local_literal":
        return f".constant {data[0]} (by decide)"
    check(tag in ("bits","unsigned"),"uncovered slot")
    f = f"⟨{data[0]},{data[1]},by decide,by decide⟩"
    return (".bits " if tag == "bits" else ".integer false ")+f


def table(rows):
    lines = ["import ExecutionDimensions", "namespace NiuePay.ExecutionDimensions",
             "set_option maxRecDepth 12000","set_option maxHeartbeats 4000000",
             "def inventory : List Decoder := ["]
    entries = []
    for key,row in rows.items():
        arms = ",".join("⟨"+str(n)+","+("none" if v is None else "some "+str(v))+"⟩"
                        for n,v in row["arms"])
        tail = ",".join(map(term,row["tail"]))
        entries.append(f'  ⟨"{key}","Current{row["length"]}_read","{row["feature"]}",'
                       f'"{row["target"]}",{row["size"]},[{arms}],[{tail}]⟩')
    lines.extend([",\n".join(entries)+"]",
        "theorem checked : inventory.all Decoder.valid = true := by decide",
        "theorem covered (d : Decoder) (mem : d ∈ inventory) (word : Nat)",
        "    (current : String → Int) (feature : String → Bool) :",
        "    emitted d word current feature = some (sail d word current feature) :=",
        "  guarded d (List.all_eq_true.mp checked d mem) word current feature",
        "theorem every_site (d : Decoder) (mem : d ∈ inventory) (a : Arm) (site : a ∈ d.arms)",
        "    (word : Nat) : cArgs d a word = some (sourceArgs d a word) ∧",
        "    formula a.length d.size = index a.length d.size :=",
        "  all_arguments d (List.all_eq_true.mp checked d mem) a site word",
        "#print axioms checked","#print axioms covered","#print axioms every_site",
        "end NiuePay.ExecutionDimensions",""])
    return "\n".join(lines)


def controls(examples):
    results = {}
    def reject(title,fn,args):
        try:
            fn(*args)
        except ValueError as error:
            results[title] = str(error)
        else:
            raise ValueError("accepted mutation "+title)
    def replace(text,old,new):
        check(old in text and old != new,"inactive edit "+old)
        return text.replace(old,new,1)
    s,c = examples["computed"]
    for title,old,new in (
            ("Sail feature","not_bool","changed"),
            ("Sail length","128 =>","256 =>"),
            ("Sail size","'esize = 32","'esize = 64"),
            ("Sail division","DIV(128, esize)","DIV(256, esize)"),
            ("Sail fallback","_ => ()","_ => throw(Error_Undefined())")):
        reject(title,sail,(replace(s[0],old,new),*s[1:]))
    def edit(title,old,new,case=c):
        reject(title,decoder,(case[0],replace(case[1],old,new),*case[2:]))
    edit("C length read","zCurrentVL_read","zCurrentSVL_read")
    edit("C feature","zHaveSME(UNIT)","zHaveSME2(UNIT)")
    edit("C exception","have_exception = true","have_exception = false")
    edit("C size","zesizze = INT64_C(32)","zesizze = INT64_C(16)")
    edit("C width","UINT64_C(3)","UINT64_C(2)")
    edit("C test","== INT64_C(128)","!= INT64_C(128)")
    edit("C divisor","ediv_int(","mult_int(")
    edit("C size operand",", zesizze);",", INT64_C(16));")
    edit("C length operand",", INT64_C(128));",", INT64_C(256));")
    edit("C product","mult_int(","ediv_int(")
    edit("C result argument",", za, zb, zda, zesizze, zn);",", za, zb, zda, zn, zesizze);")
    edit("C call order",", za, zb, zda,",", zb, za, zda,")
    edit("C first argument","INT64_C(128), zgaz3","INT64_C(256), zgaz3")
    edit("C pending","if (have_exception)","if (false)")
    edit("C folded result","INT64_C(512), za","INT64_C(513), za",examples["literal"][1])
    changed = json.loads(json.dumps(c[6]))
    changed[0][1] = ["integer_literal",512]
    reject("reused slot",decoder,(*c[:6],changed,c[-1]))
    return results


def summarize(rows,edits,files,logs):
    counts = Counter("computed" if v is None else "folded" for r in rows.values() for _,v in r["arms"])
    audited = parent.dispatch_audit.verified(files,logs)
    check(counts == {"computed":165,"folded":30} and audited == 31 and len(edits) == 21,
          "incomplete supplement")
    return dict(model=abi.dec.MODEL,operands=parent.REPORT,signatures=abi.REPORT,
                runtime=parent.values.C_HASH,controls=edits,counts=counts,
                decoders=len(rows),lengths=Counter(r["length"] for r in rows.values()),
                features=Counter(r["feature"] for r in rows.values()),
                sizes=Counter(str(r["size"]) for r in rows.values()),
                statements=sum(r["instructions"] for r in rows.values()),
                logs=logs,proof_checks=audited)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("packet","arm","operands"):
        parser.add_argument("--"+name,type=Path,required=True)
    parser.add_argument("--lean-bin",type=Path)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out",type=Path)
    mode.add_argument("--archive",type=Path)
    args = parser.parse_args()
    rows,examples = extract(args.packet,args.arm,args.operands)
    edits = controls(examples)
    files = {k:(HERE/(k+".lean")).read_text() for k in ("ExecutionOperands","ExecutionDimensions")}
    files["DimensionRows"] = table(rows)
    if args.archive:
        logs = json.loads(read(args.archive/"report.json",1 << 20,REPORT))["logs"]
    else:
        check(args.lean_bin,"supply --lean-bin for fresh replay")
        with TemporaryDirectory() as tmp:
            logs = parent.dispatch_audit.replay(files,Path(tmp)/"proof",args.lean_bin.resolve(),1)
    report = summarize(rows,edits,files,logs)
    data = {name+".lean":body.encode() for name,body in files.items()}
    data["dimensions.json"] = abi.serialize(rows,pretty=True)
    report["files"] = {k:sha256(v).hexdigest() for k,v in data.items()}
    data["report.json"] = abi.serialize(report,pretty=True)
    digest = sha256(data["report.json"]).hexdigest()
    check(digest == REPORT,"changed dimension report")
    if args.out:
        args.out.mkdir(parents=True,exist_ok=False)
        for k,v in data.items():
            (args.out/k).write_bytes(v)
    else:
        for k,v in data.items():
            check(read(args.archive/k,2 << 20) == v,"changed "+k)
    print("Checked 195 guarded SME calls, 21 edits and 31 proof dependencies.",digest)


if __name__ == "__main__":
    main()
