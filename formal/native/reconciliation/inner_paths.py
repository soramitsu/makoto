"""Compare the ordered outcome predicates of all execution-bearing inner decoders."""
from collections import Counter
import json
from pathlib import Path
import re

import execution_writes
import inner_predicates as pred
import execution_writes_paths as paths
import execution_dimensions as dims
import operand_proofs as proof
from execution_dimensions import abi,check
from execution_writes_paths import ep

INSERT,KINDS,SPECIAL = json.loads((proof.HERE/"inner_events/events.json").read_bytes())
MAY_THROW = {"z"+k for k in SPECIAL if k not in ("SetBTypeCompatible","Unreachable")}
RETURNS = proof.STAGES["returns"]["report"]
REPORT = "d407e4c85ccaf746dbf528e2b0b488163dc54c75c27625b4ecaf354e064bf201"
END = "src/builtins.sail:52.4-52.33"
FAIL = "src/v8_base.sail:4096.16-4096.17"


def special(files,model,spans):
    execution_writes.feature(files["src/impdefs.sail"])
    text = "\n".join(files.values())
    check("type is_VL('vl : Int) -> Bool = ('vl in {128, 256, 512, 1024, 2048})" in text,
          "changed legal VL values")
    check("function EndOfInstruction () = {\n    throw(Error_ExceptionTaken())\n}" in text and
          "function Unreachable () = {\n    assert(false)\n}" in text and
          "function SetBTypeCompatible x = {\n    BTypeCompatible = x\n}" in text,
          "changed helper effect")
    for loc,source in [(END,"throw(Error_ExceptionTaken())"),(FAIL,"assert(false)")]:
        name,span = loc.split(":")
        check(files[name].splitlines()[int(span.split(".")[0])-1].strip()==source,"helper span")
    def body(name):
        return model[spans["z"+name]].decode()
    terminal = body("EndOfInstruction")
    check(paths.return_observation(terminal)==[[["ExceptionTaken","",END,0]],[]] and
          paths.expand(terminal).splitlines()[6].startswith("zError_ExceptionTaken("),"other terminal helper")
    check(re.fullmatch(r'unit zUnreachable\(unit z\w+\) \{ __label__ end_function_(\d+), '
            r'end_block_exception_(\d+); unit (z\w+); \3 = sail_assert\(false, "'+
            re.escape(FAIL)+r'"\); end_function_\1: ; return \3; end_block_exception_\2: ; return UNIT; \}',
            " ".join(body("Unreachable").split())),"unreachable helper")
    check(re.fullmatch(r'unit zSetBTypeCompatible\(bool zx\) \{ __label__ end_function_(\d+), '
            r'end_block_exception_(\d+); unit (z\w+); zBTypeCompatible = zx; \3 = UNIT; '
            r'end_function_\1: ; return \3; end_block_exception_\2: ; return UNIT; \}',
            " ".join(body("SetBTypeCompatible").split())),"compatible helper")


def compatible(ctx,v,y,n,m):
    raw, = re.findall(r"zSetBTypeCompatible\((\w+)\);",y)
    check(v.startswith("SetBTypeCompatible(") and v.endswith(")"),"missing setter")
    if raw=="true":
        check(v=="SetBTypeCompatible(true)","other constant")
        return "num",1
    w = ep.unique_write(ctx.c,raw,m,"=")
    if v=="SetBTypeCompatible(BTypeCompatible_PACIXSP())":
        check(w.operands=="zBTypeCompatible_PACIXSP(UNIT)","other PAC argument")
        return "reply","BTypeCompatible_PACIXSP"
    arg, = re.findall(r"^zBTypeCompatible_BTI\((\w+)\)$",w.operands)
    check(v=="SetBTypeCompatible(BTypeCompatible_BTI(op2[2 .. 1]))","other BTI use")
    term = pred.expr("op2[2 .. 1]")
    check(ctx.c.pred(arg,w.line)==term,"other hint bits")
    return "reply","BTypeCompatible_BTI",ctx.value(term,n,w.line)


def inputs(args):
    rs,info,files,model,spans = paths.decoder_corpus(args)
    special(files,model,spans)
    enums = dict(info["enums"])
    text = model.decode()
    for name in ["Constraint","SecurityState","Feature"]:
        enums[name] = abi.compare_enum(name,files["src/v8_base.sail"],text)
    tags = {abi.encode(v):(ty,i) for ty,vs in enums.items() for i,v in enumerate(vs)}
    check(len(tags)==sum(map(len,enums.values())),"ambiguous constructor")
    _,ls = dims.pinned(args.lengths,proof.LENGTH_REPORT)
    _,ret = dims.pinned(args.returns,RETURNS)
    return rs,tags,ls,json.loads(ret["throws.json"])


def erased_arms(rs):
    data = proof.serialized([[k,d.observed] for k,d in rs.items()])
    settings = (proof.HERE/"inner_events/events.json").read_bytes()
    flags = json.loads(proof.run_checker("reconciliation/decoder_exits",["flags"],[data,settings]))
    return dict(zip(rs,flags,strict=True))


def align_events(k,decoder,q,*,changed=False,erased=None):
    source = decoder.observed
    if erased is None:
        erased = erased_arms({k:decoder})[k]
    events = []
    for ((kind,v),path,n),dead in zip(source,erased,strict=True):
        if dead:
            continue
        if k==INSERT and n==source[-1][2]:
            check([z for z,_,p in path[-2:] if not p]==[("esize","128"),("esize","256")],
                  "erased fallback cases")
            path = path[:-2]
        events.append(((kind,v),path,n))
    generated = paths.observed_c(q,None if changed else decoder.generated)
    return list(zip(events,generated,strict=True))


def make(k,pairs,s,q,ctx,multi,assertions,unreachable,throws,stats):
    checks,events,records,erased = [],[],[],[]
    calls = 0
    errors = iter(throws)
    gated = None
    no = -1
    for idx,(((kind,v),a,n),((other,y),b,m)) in enumerate(pairs):
        check(kind==other,"other effect")
        stats[kind] += 1
        if kind=="call":
            gate = bool(a and a[0][0]=="ConditionPassed()")
            check(gated in (None,gate),"partial gating")
            gated = gate
            if multi:
                check(gate==multi["gated"],"selector gate")
                shape = [[u,int(p),side] for (u,p),_,side in a[int(gate):]]
                check(shape==multi["guards"][calls],"other arm")
            else:
                check(len(a)==int(gate) and len(b)==len(a),"single arm")
            if gate:
                check(a[0][2] and b[0][2] and q.pred(*b[0][:2])==("condition",),"other entry gate")
            calls += 1
            continue
        guard,drop = pred.path(s,q,a,b)
        erased.extend(drop)
        active = ctx.guard(guard)
        if kind=="assert":
            no += 1
            span, = re.findall(r'"(src/[^"]+)"',q.lines[m])
            term = pred.test(s,q,v,n,y,m)
            value = ctx.value(term,n,m)
            if (k,no) in assertions:
                check(assertions[k,no]==calls and pairs[idx+1][0][0][0]=="call" and
                      a==pairs[idx+1][0][1] and b==pairs[idx+1][1][1],"wrong call assertion")
                checks.append((calls,value,span))
                continue
            if (k,no) in unreachable:
                check(value==("num",0) and v=="false" and multi,"other selector fallback")
                continue
            action = ("require",value,span)
        elif kind in KINDS:
            tag,arg,span,_ = next(errors)
            check((tag,arg)==(kind,v) and arg==y,"changed payload")
            action = ("error",kind,arg,span)
        elif kind=="EndOfInstruction":
            check(v==kind+"()" and "zEndOfInstruction(UNIT);" in y,"end arguments")
            action = ("error","ExceptionTaken","",END)
        elif kind=="Unreachable":
            check(v==kind+"()" and "zUnreachable(UNIT);" in y,"unreachable arguments")
            action = ("failed",FAIL)
        elif kind=="SetBTypeCompatible":
            action = ("compatible",compatible(ctx,v,y,n,m))
        else:
            check("z"+kind in MAY_THROW,"other helper")
            action = ("helper",kind,idx)
        check(not calls,"unexpected post-call effect")
        events.append((active,action))
        records.append((n,m))
    check(next(errors,None) is None and calls==(multi["count"] if multi else 1),"unmatched event")
    check(all(v.strip() in ("}", "},","};","()","_ => ()","_ => {","assert(false)")
              for v in s.text.rsplit("execute_",1)[1].splitlines()[1:]),"nonterminal source")
    return (tuple(events),tuple(checks)),(records,erased,gated,calls)


def run(rs,tags,ls,throws):
    selection = json.loads(ls["paths.json"])
    checks = {(k,a):i for k,a,i,b in json.loads(ls["assertions.json"]) if a==b}
    defaults = set(map(tuple,json.loads(ls["unreachable.json"])))
    check(len(checks)==75 and len(defaults)==58,"selector assertions")
    result,stats = {},Counter()
    offset = 0
    erased = erased_arms(rs)
    for k,decoder in rs.items():
        fields = decoder.fields
        s = ep.Sail(decoder.source)
        s.paths = paths.source_paths(s.text)
        q = pred.Flow(decoder.target,{n:v[1] for n,v in fields.items()}|s.widths)
        pred.configure(s,q)
        ctx = pred.Context(s,q,fields,tags)
        try:
            pairs = align_events(k,decoder,q,erased=erased[k])
            result[k] = make(k,pairs,s,q,ctx,selection.get(k),checks,defaults,throws[k],stats)
        except Exception as error:
            raise ValueError(k) from error
        if k in selection:
            check(selection[k]["offset"]==offset,"changed selector order")
        offset += result[k][1][-1]
    check(len(result)==3909 and offset==11235,"coverage")
    return result,stats


def tables(result,stats):
    refs,raw = proof.expressions("paths",[row for row,_ in result.values()])
    events = {}
    erased = Counter()
    for k,((early,checks),(records,drop,gate,count)) in result.items():
        erased.update(item[0] for item in drop)
        def render(a):
            return [refs[x] if isinstance(x,tuple) else x for x in a]
        events[k] = [gate,count,[[n,m,refs[q],render(a)]
                      for (n,m),(q,a) in zip(records,early,strict=True)],
                      [render(v) for v in checks],drop]
    report = dict(totals=stats,expressions=len(refs),erasures=erased,
                  oracles=proof.contracts([list(refs)])[0],returns=RETURNS,
                  lengths=proof.LENGTH_REPORT)
    return raw,dict(events=events,expressions={v:k for k,v in refs.items()}),report



def mutations(rs):
    code = next(d.code for d in rs.values() if 'throw(Error_See("' in d.body and
                "if (have_exception)" in d.code and "zError_See(&" in d.code)
    def reject(op,what):
        try:
            op()
        except (KeyError,ValueError,StopIteration):
            return what
        raise ValueError("accepted "+what)
    original = paths.return_observation(code,transfers=True)
    def matching(mutant):
        actual = paths.return_observation(mutant,transfers=True)
        check(actual[:2]==original[:2],"different throw")
        check(actual[2]==original[2],"different terminal")
    cases = []
    for old,new in [("zError_See(","zError_Undefined("),("have_exception = true;","have_exception = false;"),
                    ("(throw_location, \"src/","(throw_location, \"src/bad"),
                    ("goto end_block_exception_","goto end_function_"),
                    ("if (have_exception)","if (false)")]:
        check(old in code,"no such transfer")
        cases.append(reject(lambda:matching(code.replace(old,new,1)),old))
    def branch(other):
        decoder = rs["zdecode_ABS_Z_P_Z__"]
        c = decoder.code.replace("zHaveSME(UNIT)",other)
        s,q = paths.base(decoder.body,c,decoder.fields)
        q = pred.Flow(c,q.widths)
        e1,e2 = align_events("zdecode_ABS_Z_P_Z__",decoder,q,changed=True)[0]
        pred.path(s,q,e1[1],e2[1])
    branch("zHaveSME(UNIT)")
    cases.append(reject(lambda:branch("zHaveSVE(UNIT)"),"feature operand"))
    cases.append(reject(lambda:execution_writes.feature("function HaveFP16Ext() = false\n"),"FP16"))
    cases.append(reject(lambda:paths.compact(["0b00","0b01","0b11"]),"non-covering cases"))
    return cases


NEGATIVE = ['(ActionTest : Bool) = true',
            'Decision.exception (.failed "a") = Decision.out .quiet',
            'Fault.error "Undefined" "" "a" = Fault.error "Unpredictable" "" "a"',
            'Fault.error "See" "alias" "a" = Fault.error "See" "other" "a"']
IMPORTS = """import PathRows
open NiuePay.InnerPaths
def ActionTest := (encode (Response.thrown (σ := Unit) ⟨false,()⟩ (.failed "x"))).exception.isNone"""


def qualify(args):
    rs,tags,ls,throws = inputs(args)
    result,stats = run(rs,tags,ls,throws)
    raw,data,report = tables(result,stats)
    report["mutations"] = mutations(rs)
    modules = {name[:-5]:raw.decode() for name,raw in ls.items() if name.endswith(".lean")}
    modules.update(InnerPaths=(proof.HERE/"InnerPaths.lean").read_text(),PathRows=raw)
    return modules,data,report


def main():
    p = proof.parser(__doc__)
    for key in ("operands","lengths","returns"):
        p.add_argument("--"+key,type=Path,required=True)
    args = p.parse_args()
    modules,data,report = qualify(args)
    print(report["totals"],report["expressions"],flush=True)
    proof.seal(args,REPORT,modules,data,report,IMPORTS,NEGATIVE)


if __name__=="__main__":
    main()
