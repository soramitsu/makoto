"""Instantiate feature, register and constraint reads and the MOPS gate."""
from collections import Counter
import json
from pathlib import Path
import re

import terminal_boot as features
import inner_paths
from inner_paths import pred,paths,exits,abi,dims,check,proof,ep
from execution_dimensions import read

REPORT = "0f107b676d518bfae5b357ccf6142c78948021ca053141c9118b1354ba71c7ef"
FIELDS = [("HCR_EL2","TGE"),("HCR_EL2","E2H"),("HCRX_EL2","MSCEn"),
          ("SCTLR_EL2","MSCEn"),("SCTLR_EL1","MSCEn"),("SCTLR_EL1","UMA")]


class Flow(pred.Flow):
    def read(self,raw,line,path):
        if raw=="zIsHCRXEL2Enabled(UNIT)":
            return "state","zIsHCRXEL2Enabled"
        for reg,field in FIELDS:
            if raw==f"z_get_{reg}_Type_{field}(z{reg})":
                return "state",f"{reg}[{field}]"
        return super().read(raw,line,path)


def source(expr):
    for token,operator in [(" | ","or"),(" & ","and"),(" == ","eq")]:
        pieces = ep.split_level(expr,token)
        if len(pieces)>1:
            return pred.fold(operator,list(map(source,pieces)))
    if expr.startswith("(") and expr.endswith(")"):
        return source(expr[1:-1])
    if expr=="not_bool(IsHCRXEL2Enabled())":
        return "not",("state","zIsHCRXEL2Enabled")
    if expr in [f"{r}[{f}]" for r,f in FIELDS]:
        return "state",expr
    return pred.expr(expr)


def mops(base,code):
    definition = features.sail_function("CheckMOPSEnabled",base)
    raw = definition.split("\n",1)[1].removesuffix("\n}")
    tests = re.findall(r"^    if (.+) then \{$",raw,re.M)
    check(len(tests)==3 and raw=="".join(
        f"    if {v} then {{\n        throw(Error_Undefined())\n    }};\n"
        for v in tests)+"    ()","wrong gate")
    line = base.count("\n",0,base.index(definition))+1
    throws = [("Undefined","",f"src/v8_base.sail:{i}.8-{i}.32",0)
              for i in range(line+2,line+9,3)]
    check(exits.Return(code).earlier()==(throws,[]),"wrong helper fault")
    q = Flow(code,{})
    ctx = pred.Context(ep.Sail(raw),q,{},{})
    conditions = []
    for i,((tag,arg),guard,_) in enumerate(paths.observed_c(q)[1:]):
        (name,m,side), = guard
        a = source(tests[i])
        check((tag,arg)==("Undefined","") and side and q.pred(name,m)==a,"other guard "+name)
        conditions.append((ctx.value(a,0,m),throws[i][2]))
    check(len(conditions)==3 and " = UNIT;\nend_function_" in code,"non-unit path")
    return conditions


def fields(base,body):
    result = []
    for reg,name in FIELDS:
        block, = re.findall(r"bitfield "+reg+r"_Type : bits\(64\) =\s*\{([^}]+)\}",base)
        bit, = re.findall(r"\b"+name+r" : (\d+)\.\.\1\b",block)
        key = f"z_get_{reg}_Type_{name}"
        raw = " ".join(body(key).split())
        check(re.fullmatch(r"uint64_t "+key+r"\(struct z"+reg+r"_Type zv\) \{ __label__ "
            r"end_function_(\d+), end_block_exception_(\d+); uint64_t (z\w+); uint64_t (z\w+); "
            r"\4 = zv.zbits; \3 = \(safe_rshift\(UINT64_MAX, 64 - 1\) & \(\4 >> INT64_C\("+
            bit+r"\)\)\); end_function_\1: ; return \3; end_block_exception_\2: ; "
            r"return UINT64_C\(0xdeadc0de\); \}",raw),"getter "+key)
        check(int(bit)<64,"large shift")
        result.append((f"state.{reg}[{name}]",reg,int(bit)))
    return result


def choices(text,model,body,oracles):
    check("function ConstrainUnpredictable which = {\n    return(__UNKNOWN_Constraint())\n}" in text and
          "function __UNKNOWN_Constraint () = undefined\n" in text,"other choice")
    def match(name,pattern):
        raw = re.sub(r"/\*[^*]+\*/","",body("z"+name))
        check(re.fullmatch(pattern," ".join(raw.split())),"changed "+name)
    for name,reply in (("undefined_Constraint","zConstraint_NONE"),
                       ("__UNKNOWN_Constraint",r"zundefined_Constraint\(UNIT\)")):
        match(name,"enum zConstraint z"+name+r"\(unit z\w+\) \{ __label__ end_function_(\d+), "
              r"end_block_exception_(\d+); enum zConstraint (z\w+); \3 = "+reply+
              r"; end_function_\1: ; return \3; end_block_exception_\2: ; return zConstraint_ADDITIONAL_DECODE; \}")
    match("ConstrainUnpredictable",r"enum zConstraint zConstrainUnpredictable\(enum zUnpredictable zwhich\) "
          r"\{ __label__ cleanup_(\d+), end_cleanup_(\d+), end_function_(\d+), end_block_exception_(\d+); "
          r"enum zConstraint (z\w+); \5 = z__UNKNOWN_Constraint\(UNIT\); goto cleanup_\1; "
          r"goto end_cleanup_\2; cleanup_\1: ; goto end_function_\3; end_cleanup_\2: ; end_function_\3: ; "
          r"return \5; end_block_exception_\4: ; return zConstraint_ADDITIONAL_DECODE; \}")
    check(abi.compare_enum("Constraint",text,model)[0]=="Constraint_NONE","other ordinal")
    constants = {k:0 for k in oracles if k.startswith("zUnpredictable_")}
    check(len(constants)==7,"choice inventory")
    for i in range(4):
        bits = f"0b{i:02b}"
        check(f"let EL{i} : bits(2) = {bits}\n" in text and
              len(re.findall(r"zEL"+str(i)+" = ",model))==1 and
              re.search(r"(zgsz3\d+) = UINT64_C\("+bits+r"\);\n  zEL"+str(i)+r" = \1;",model),
              "EL constant")
        constants[f"zEL{i}"] = i
    return constants


def tables(args):
    r,archive = dims.pinned(args.paths,inner_paths.REPORT)
    events = json.loads(archive["events.json"])
    hooks = [a for _,_,es,_,_ in events.values() for _,_,_,a in es if a[0]=="helper"]
    check(sum(a[1]=="CheckMOPSEnabled" for a in hooks)==40,"wrong call count")
    tree = args.packet/"inputs/new/arm-v9.4-a"
    files = {k:read(tree/k,12<<20,h).decode() for k,h in abi.source.pin.arm(tree,"new")[0]["inputs"]}
    text = "\n".join(files.values())
    model = read(args.arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",512<<20,abi.dec.MODEL)
    inventory,_ = features.feature_bodies(text.encode(),model)
    names,_,wrappers = json.loads(inventory)
    keys = [k for k in r["oracles"] if k.startswith("state.zHave")]
    check(len(keys)==71 and wrappers["HaveSME"]==233,"feature inventory")
    aliases = {k:wrappers[k[7:]] for k in keys}
    spans = abi.census.index(model)
    def body(k):
        return model[spans[k]].decode()
    base = files["src/v8_base.sail"]
    constants = choices(text,model.decode(),body,r["oracles"])
    getters = fields(base,body)
    code = body("zCheckMOPSEnabled")
    program = mops(base,code)
    errors = []
    for what,before,after in [("field","Type_E2H","Type_TGE"),
        ("gate","zIsHCRXEL2Enabled(UNIT)","zEL2Enabled(UNIT)"),
        ("throw","31880.8-31880.32","31877.8-31877.32")]:
        changed = code.replace(before,after,1)
        check(changed!=code,"empty mutation")
        try:
            mops(base,changed)
        except ValueError:
            errors.append(what)
        else:
            raise ValueError("accepted "+what)
    unresolved = set(r["oracles"])-aliases.keys()-constants.keys()-{k for k,_,_ in getters}-{
        "feature","condition"}
    unresolved.update(set(proof.contracts([list(program)])[0])-constants.keys()-{k for k,_,_ in getters})
    residual = Counter(a[1] for a in hooks if a[1]!="CheckMOPSEnabled")
    report = dict(paths=inner_paths.REPORT,wrappers=len(aliases),indices=len(set(aliases.values())),
                  open_reads=sorted(unresolved),other_helpers=residual,mutations=errors)
    data = dict(aliases=aliases,constants=constants,getters=getters,mops=program)
    modules = {p[:-5]:v.decode() for p,v in archive.items() if p.endswith(".lean") and p!="PathRows.lean"}
    for name in ["InnerObserve","FeatureBank"]:
        modules[name] = (proof.HERE/(name+".lean")).read_text()
    modules["ObservationRows"] = module(**data)
    return modules,data,report


def module(aliases,constants,getters,mops):
    refs,defs = proof.expressions("terms",[term for term,_ in mops])
    lines = ["import InnerObserve","namespace NiuePay.InnerObserve",
                     "open ExecutionWrites InnerPaths FeatureBank","set_option autoImplicit false",
                     "set_option maxRecDepth 8192"]
    lines.extend(defs.splitlines())
    bindings = ",\n  ".join(f'("{k}",⟨{v},by decide⟩)' for k,v in aliases.items())
    nums = ", ".join(f'("{k}",{v})' for k,v in constants.items())
    fields = ", ".join(f'("{k}","{v}",{w})' for k,v,w in getters)
    tests = ",\n  ".join(f'⟨{refs[term]},.raise (.error "Undefined" "" "{span}")⟩'
                         for term,span in mops)
    lines.extend([f"""def table : Table := ⟨[
  {bindings}],
  [{nums}],
  [{fields}], ⟨233,by decide⟩⟩
def events : List Event := [
  {tests}]""","""
theorem simple : pure events := by
  intro e h
  simp [events] at h
  rcases h with rfl|rfl|rfl <;> exact ⟨_,rfl⟩

theorem names : table.names.length = 71 := by rfl

theorem sve {σ : Type} (m : Machine σ) (b : Boot) (s : Store σ) (c : Bool) :
    (configure m table b c).read s "state.zHaveSVE" [] = bit (b.implementation 81) := by
  change bit (query b c ⟨81,by decide⟩) = _
  cases c
  · simp [query,sail]
  · rw [query_eq]; simp [query,sail]

theorem sme {σ : Type} (m : Machine σ) (b : Boot) (c : Bool) :
    (configure m table b c).lengths.sme = b.implementation 233 := by
  change query b c ⟨233,by decide⟩ = _
  cases c
  · simp [query,sail]
  · rw [query_eq]; simp [query,sail]

theorem every {σ : Type} (m : Machine σ) (b : Boot)
    (others : Others m) (code : Code) (s : Store σ) (out : InnerLengths.Exit) :
    follow (install (configure m table b true) events) code true out s =
    follow (install (configure m table b false) events) code false out s :=
  decoder m table b events simple others code s out

#print axioms simple
#print axioms names
#print axioms sve
#print axioms sme
#print axioms every
end NiuePay.InnerObserve
"""])
    return "\n".join(lines)


IMPORTS = "import ObservationRows\nopen NiuePay.InnerObserve"
NEGATIVE = ["table.names.length = 70","events.length = 2","table.sme.val = 81"]


def main():
    p = proof.parser(__doc__)
    p.add_argument("--paths",type=Path,required=True)
    args = p.parse_args()
    modules,data,report = tables(args)
    print(report["indices"],"feature indices,",report["other_helpers"],flush=True)
    proof.seal(args,REPORT,modules,data,report,IMPORTS,NEGATIVE)


if __name__=="__main__":
    main()

