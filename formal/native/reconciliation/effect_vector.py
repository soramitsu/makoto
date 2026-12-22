#!/usr/bin/env python3
"""SVE integer vector body qualification and exact reached-call composition."""
from collections import Counter
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

import effect_vector_lean as lean
import effect_vector_reader as reader
import effect_vector_terms as terms
import execution_sites
import inner_completion
import inner_selected
import operand_proofs as proof
from open_operands import abi,base,check,dims,read

REPORT = "ea33f0692943b8ace351d1d3567d0b260b4dba75455205c914b030f8ea49eeb1"
PINS = dict(completion=inner_completion.REPORT,selected=inner_selected.REPORT)
NEGATIVE = ["independent (.node .add .previous .lane .lane) = true",
            "satShift true 8 (-100) = -8",
            "pair true 8 10 255 = 255",
            "anyBit true 2 16 128 = true",
            "target0.arity = 0",
            "arity 0 = 4"]
IMPORTS = "import VectorEffectCompletion\nopen NiuePay.VectorEffect"
OUTSIDE = set("""XAR_Z_ZZI__ DUPQ_Z_Zi__ UDIV_Z_P_ZZ__ SDIV_Z_P_ZZ__ UDIVR_Z_P_ZZ__
SDIVR_Z_P_ZZ__ UXTH_Z_P_Z__ UXTW_Z_P_Z__ SXTH_Z_P_Z__ SXTW_Z_P_Z__
CLASTA_Z_P_ZZ__ CLASTB_Z_P_ZZ__ CPY_Z_P_R__ CPY_Z_P_V__ DUP_Z_R__
URECPE_Z_P_Z__ URSQRTE_Z_P_Z__ PMOV_Z_PI_B PMOV_Z_PI_H PMOV_Z_PI_S PMOV_Z_PI_D""".split())


def candidates(decls,sigs):
    found = set()
    for k in sigs:
        d = decls[k]
        s = " ".join(d.body.split())
        if not (s.startswith(reader.START) and s.count("foreach")==1 and
                "Z_set(" in s and "esize" in d.pattern and "FP" not in s and
                "DecodePredCount(" not in s):
            continue
        if "P_read(" in s:
            if any(x in s for x in ("Mem","AccDesc","SVEAddress","Replicate")):
                continue
        elif "if " in s:
            continue
        found.add(k)
    deferred = {"zexecute_"+k for k in OUTSIDE}
    check(len(found)==302 and deferred<=found,"changed vector candidate family")
    return sorted(found-deferred)


def modules(inner):
    files = {}
    for key,pin in PINS.items():
        _,bundle = dims.pinned(inner/key,pin)
        for name,b in bundle.items():
            if name.endswith(".lean"):
                check(files.setdefault(name[:-5],b.decode())==b.decode(),"changed parent "+name)
    return files


def bind(a,rows,doc,sites,files):
    _,cl = dims.pinned(a.operands/"closure",execution_sites.PARENTS["closure"])
    programs = json.loads(cl["programs.json"])
    _,op = dims.pinned(a.root/"execution-operands",base.REPORT)
    ordinary = json.loads(op["positions.json"])
    check(all(files[k[:-5]].encode()==src for k,src in sites.items() if k.endswith(".lean")),
          "different site modules")
    check(all(op[k+".lean"]==files[k].encode() for k in ("ExecutionRows","ExecutionOperands")),
          "different ordinary operands")
    labels,slots = [json.loads(sites[k+".json"]) for k in ("labels","sites")]
    census = json.loads(doc["sites.json"])
    names = {r["target"]:r for r in rows}
    calls = []
    for n,((k,i,t),(gate,p)) in enumerate(zip(labels,slots,strict=True)):
        if t not in names:
            continue
        idx = ordinary["calls"][k][i]
        fields = ordinary["rows"][idx]
        check(not gate and census[k]["target"]==t and fields[0][0]=="integer_literal"
              and fields[0][1] in [128,256,512,1024,2048]
              and len(fields)==len(names[t]["parameters"])==len(programs[p][1]),
              "binding "+k)
        calls.append([n,k,i,t,p,idx,fields[0][1],len(fields),ordinary["complete"][idx]])
    expected = {(k,i,r["target"]) for k,r in census.items() if r["target"] in names
                for i in range(len(r["calls"]))}
    check({tuple(z[1:4]) for z in calls}==expected and len(calls)==len(expected)==1675
          and len({z[1] for z in calls})==281 and {z[3] for z in calls}==names.keys()
          and len({z[4] for z in calls})==340 and sum(z[7] for z in calls)==9240,
          "changed vector call domain")
    return calls,programs


def load(a):
    files = modules(a.inner)
    _,doc = dims.pinned(a.arm/"compiler/execution-formals",abi.REPORT)
    report,sites = dims.pinned(a.operands/"sites",execution_sites.REPORT)
    check(report["signatures"]==abi.REPORT and report["model"]==abi.dec.MODEL,"model binding")
    tree = a.packet/"inputs/new/arm-v9.4-a"
    inputs = abi.source.pin.arm(tree,"new")[0]["inputs"]
    sail = {k:read(tree/k,12<<20,p).decode() for k,p in inputs}
    decls,_ = abi.source_syntax(sail)
    model = read(a.arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",512<<20,abi.dec.MODEL)
    spans = abi.census.index(model)
    sigs = json.loads(doc["signatures.json"])
    check(len(sigs)==2573,"changed execution universe")
    rows,examples = [],[]
    for k in candidates(decls,sigs):
        d,c = decls[k],model[spans[k]].decode()
        sig = sigs[k]
        params = sig["parameters"]
        sailTree = reader.source(d.body,d.pattern,params)
        cTree,cost,conversions = reader.generated(k,c,params)
        check(cTree==sailTree,"different projected traces "+k)
        src,dst = (terms.project(t,params) for t in (sailTree,cTree))
        check(src==dst and "zDecodePredCount(" not in c,"different vector operation "+k)
        digest = proof.digest
        rows.append(dict(target=k,source=src,emitted=dst,parameters=params,domain=sig["finite"],
                         sailBody=digest(d.body.encode()),cBody=digest(c.encode()),
                         trace=digest(proof.serialized(sailTree)),cost=cost,
                         predicated="P_read(" in d.body))
        examples.append((k,d.body,d.pattern,c,params,sailTree,conversions))
    calls,programs = bind(a,rows,doc,sites,files)
    files["VectorEffect"] = (proof.HERE/"VectorEffect.lean").read_text()
    files["VectorEffectRows"] = lean.render(rows,calls,programs)
    files["VectorEffectCompletion"] = (proof.HERE/"VectorEffectCompletion.lean").read_text()
    return files,rows,calls,examples,model



def controls(examples):
    counts = Counter()
    def reject(label,run,before,modified):
        check(modified!=before,"empty mutation")
        try:
            run(modified)
        except (ValueError,KeyError,reader.Need):
            counts[label] += 1
            return
        raise ValueError("accepted mutation "+label)
    for k,s,p,c,params,tree,_ in examples:
        def changed_sail(text):
            check(reader.source(text,p,params)==tree,"source term")
        def changed_c(text):
            check(reader.generated(k,text,params)[0]==tree,"generated term")
        reject("Sail lane",changed_sail,s,
               re.sub(r"Elem_set\(result, ([^,]+),",r"Elem_set(result, (\1) + 1,",s,count=1))
        reject("C induction",changed_c,c,
               re.sub(r"ze = \(ze \+ z\w+\);","ze = (ze + INT64_C(2));",c,count=1))
        reject("C trap test",changed_c,c,c.replace("if (have_exception)", "if (true)",1))
        if "sail_signed(" in c:
            reject("C sign",changed_c,c,c.replace("sail_signed(","sail_unsigned(",1))
        if "ActivePredicateElement(" in s:
            reject("Sail predicate",changed_sail,s,s.replace(
                "ActivePredicateElement(mask, e,","ActivePredicateElement(mask, e + 1,",1))
    return counts


def audit(a):
    import effect_vector_bounds as ranges
    files,rows,calls,examples,_ = load(a)
    edits = controls(examples)
    for r,(k,s,p,c,params,t,conversions) in zip(rows,examples,strict=True):
        check(k==r["target"],"target order")
        r["machine"] = ranges.machine(params,r["domain"],conversions,r["source"])
        r["placements"] = ranges.bounds(params,r["domain"],t,r["source"])
    info = dict(model=abi.dec.MODEL,signatures=abi.REPORT,parents=PINS,
                sites=execution_sites.REPORT,ordinary=base.REPORT,
                targets=len(rows),decoders=len({r[1] for r in calls}),calls=len(calls),
                predicated=sum(r["predicated"] for r in rows),
                positions=sum(r[7] for r in calls),programs=len({r[4] for r in calls}),
                complete=sum(int(r[8]) for r in calls),
                operations=sum(r["cost"][0] for r in rows),paths=sum(r["cost"][2] for r in rows),
                machine=sum(r["machine"][0] for r in rows),
                placements=sum(r["placements"] for r in rows),
                controls=edits)
    return files,dict(targets=[r["target"] for r in rows],rows=rows,calls=calls),info


def finish(a,files,tables,info,logs):
    data = {k+".json":proof.serialized(v) for k,v in tables.items()}
    data.update({name+".lean":s.encode() for name,s in files.items()})
    info.update(audited=proof.validate(files,logs),logs=logs,negative=NEGATIVE,
                files={k:proof.digest(v) for k,v in data.items()})
    data["report.json"] = proof.serialized(info)
    pin = proof.digest(data["report.json"])
    print("Vector effects",pin,len(files),"modules",info["audited"],"declarations",
          info["targets"],"targets",info["calls"],"sites",info["positions"],"arguments")
    check(pin==REPORT,"vector pin")
    if a.archive:
        check({p.name for p in a.archive.iterdir()}==data.keys(),"vector inventory")
        for k,b in data.items():
            check(read(a.archive/k,16<<20)==b,"changed "+k)
    else:
        a.out.mkdir(parents=True,exist_ok=False)
        for k,b in data.items():
            (a.out/k).write_bytes(b)


def options(doc):
    p = proof.parser(doc)
    for name in ("operands","inner"):
        p.add_argument("--"+name,type=Path,required=True)
    return p


def main():
    p = options(__doc__)
    p.add_argument("--jobs",type=int,choices=range(1,5),default=2)
    a = p.parse_args()
    check(bool(a.lean_bin)==bool(a.out),"use --lean-bin with --out")
    files,tables,info = audit(a)
    if a.archive:
        logs = json.loads(read(a.archive/"report.json",1<<20,REPORT))["logs"]
    else:
        with TemporaryDirectory() as tmp:
            work = Path(tmp)/"proof"
            logs = base.dispatch_audit.replay(files,work,a.lean_bin.resolve(),a.jobs)
            proof.reject(work,a.lean_bin.resolve(),IMPORTS,NEGATIVE)
    finish(a,files,tables,info,logs)


if __name__=="__main__":
    main()
