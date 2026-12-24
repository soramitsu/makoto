#!/usr/bin/env python3
"""Qualify integer comparisons and Boolean operations writing SVE predicates."""
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import effect_predicate_reader as reader
import effect_vector as vector
import effect_vector_lean as index
import execution_sites
from open_operands import abi,base,check,dims,read
import operand_proofs as proof

REPORT = "7e46edae326580a7558d4a3e06e00162f87e44d2cb95de7bda3e620ff6a44914"
FALSE = ["logic true false .pBic = false","logic false true .pSel = true",
         "relation [.unit,.unit,.unit,.unit,.unit,.unit,.tag \"SVECmp\" 4] 1 2 = false",
         "scan false 0 255 8 8 = (false,false,false,false)",
         "scan false 5 4 8 3 = (true,false,true,false)"]
IMPORTS = "import PredicateEffectCompletion\nopen NiuePay.PredicateEffect"


def render(rows,calls,programs):
    lines = [index.INTRO.replace("VectorEffect","PredicateEffect")]
    names = {}
    for r in rows:
        k = r["target"]
        tag = f"target{len(names)}"
        names[k] = tag
        lines.append(f'def {tag} : Target := ⟨"{k}",{len(r["parameters"])},'
                     f'.{r["source"]},.{r["emitted"]},rfl⟩')
    lines.append("def targets := ["+",".join(names.values())+"]")
    lines.append("def arity := VectorEffect.arity")
    lines.append(index.BODY)
    arr = ["none"]*11235
    for n,k,i,t,p,*_ in calls:
        check(arr[n]=="none","duplicate site")
        arr[n] = f'some ⟨"{k}",{i},{names[t]},{p}⟩'
    keys = []
    for n in range(0,len(arr),96):
        key = "chunk"+str(n)
        keys.append(key)
        lines.append(f"def {key} : List (Option Binding) := ["+",".join(arr[n:n+96])+"]")
    lines.append("def bindings := ["+",".join(keys)+"].flatten")
    end = index.END.replace("VectorEffect","PredicateEffect")
    end = end.replace("p.2.length) := by rfl","p.2.length) := VectorEffect.correctArity")
    arity = sum(len(programs[x[4]][1]) for x in calls)
    lines.append(end.replace("NUMCALLS",str(len(calls))).replace("NUMTARGETS",str(len(rows)))
                 .replace("NUMSLOTS",str(arity)))
    return "\n".join(lines)


def inventory(a):
    _,doc = dims.pinned(a.arm/"compiler/execution-formals",abi.REPORT)
    _,site = dims.pinned(a.operands/"sites",execution_sites.REPORT)
    _,closure = dims.pinned(a.operands/"closure",execution_sites.PARENTS["closure"])
    _,plain = dims.pinned(a.root/"execution-operands",base.REPORT)
    _,parent = dims.pinned(a.vector,vector.REPORT)
    for k,text in vector.modules(a.inner).items():
        check(parent[k+".lean"]==text.encode(),"changed dependency "+k)
    check(all(parent[k]==b for k,b in site.items() if k.endswith(".lean")),"operand inventory")
    files = {k[:-5]:b.decode() for k,b in parent.items() if k.endswith(".lean")}
    old = set(json.loads(parent["targets.json"]))
    sigs = json.loads(doc["signatures.json"])
    root = a.packet/"inputs/new/arm-v9.4-a"
    tree = {k:read(root/k,12<<20,p).decode() for k,p in abi.source.pin.arm(root,"new")[0]["inputs"]}
    decls,_ = abi.source_syntax(tree)
    model = read(a.arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",512<<20,abi.dec.MODEL)
    ix = abi.census.index(model)
    enum = "enum zSVECmp { "+", ".join("zCmp_"+k for k in reader.TAGS)+" };"
    check(("\n"+enum+"\n").encode() in model,"C comparison order")
    sourceEnum = "enum SVECmp = {"+", ".join("Cmp_"+k for k in reader.TAGS)+"}"
    check(sourceEnum in tree["src/v8_base.sail"].splitlines(),"Sail comparison order")
    selected = sorted(k for k in sigs if " ".join(decls[k].body.split()) in reader.TEMPLATES)
    check(len(selected)==43 and old.isdisjoint(selected),"changed predicate family")
    rows,examples = [],[]
    for k in selected:
        s,c = decls[k],model[ix[k]].decode()
        params = sigs[k]["parameters"]
        a0 = reader.source(s.body,s.pattern,params)
        a1,count,branches = reader.generated(k,c,params)
        check(a0==a1,"different predicate transfer "+k)
        rows.append(dict(target=k,source=a0,emitted=a1,parameters=params,
                         domain=sigs[k]["finite"],cost=[count,branches],
                         sailBody=proof.digest(s.body.encode()),cBody=proof.digest(c.encode())))
        examples.append((k,s,c,params,a0))
    positions = json.loads(plain["positions.json"])
    labels = json.loads(site["labels.json"])
    table = json.loads(site["sites.json"])
    programs = json.loads(closure["programs.json"])
    calls = []
    for n,((k,i,t),(gate,p)) in enumerate(zip(labels,table,strict=True)):
        if t not in selected:
            continue
        j = positions["calls"][k][i]
        fields = positions["rows"][j]
        check(not gate and positions["complete"][j] and fields[0]==["integer_literal",128<<i]
              and len(fields)==len(sigs[t]["parameters"])==len(programs[p][1]),"site mismatch")
        if t.startswith("zexecute_CMP"):
            check(fields[6][:2]==["enumVal","SVECmp"] and fields[6][2]<6,"wrong enumeration")
        calls.append([n,k,i,t,p,j,len(fields)])
    check(len(calls)==215 and len({r[1] for r in calls})==43 and sum(r[6] for r in calls)==1590
          and {r[3] for r in calls}==set(selected),"incomplete predicate binding")
    files["PredicateEffect"] = (proof.HERE/"PredicateEffect.lean").read_text()
    files["PredicateEffectRows"] = render(rows,calls,programs)
    # Reinstantiate the checked caller composition with the new family,
    # including proofs of exact index, arity and immediate exception test.
    files["PredicateEffectCompletion"] = files["VectorEffectCompletion"].replace(
        "VectorEffect","PredicateEffect")
    return files,rows,calls,examples,model



def controls(examples):
    edits = Counter()
    for k,s,c,params,mode in examples:
        def emit(raw):
            return reader.generated(k,raw,params)[0]
        def sail(raw):
            return reader.source(raw,s.pattern,params)
        def reject(label,read,old,new):
            check(old!=new,"empty mutation")
            try:
                res = read(new)
            except (ValueError,KeyError,reader.vector.Need):
                res = None
            check(res!=mode,"unnoticed "+label)
            edits[label] += 1
        reject("Sail destination",sail,s.body,s.body.replace("P_set(d, PL)","P_set(0, PL)"))
        reject("C trap",emit,c,c.replace("if (have_exception)","if (true)",1))
        if "zPSTATE.zN =" in c:
            reject("C flag write",emit,c,c.replace("zPSTATE.zN =","zPSTATE.zC =",1))
        if mode in reader.CMP:
            reject("C enum",emit,c,c.replace("zCmp_EQ !=","zCmp_NE !=",1))
            reject("C relation",emit,c,c.replace(" = eq_int("," = zneq_int(",1))
        if mode in reader.LOGIC:
            reject("Sail predicate",sail,s.body,s.body.replace(
                "ActivePredicateElement(mask, e,","ActivePredicateElement(operand1, e,",1))
    return edits


def verify(labels,expected,observed,denied):
    n = len({r[0] for r in labels})
    width = 42*8
    check(len(denied)==(n+1)*width and denied==denied[:width]*(n+1),"disabled predicate")
    check(int.from_bytes(denied[:8],"little")==1 and
          int.from_bytes(denied[8:16],"little")==0x66000000,"predicate exception")
    check(len(observed)==40*len(labels) and observed==expected,"destination or NZCV")


def prepare(a):
    import effect_predicate_trials as trials
    files,rows,calls,examples,model = inventory(a)
    edits = controls(examples)
    driver = trials.harness(model,rows)
    inputs,expected,labels = trials.records(rows)
    runtime = base.values.runtime(a.packet)
    if a.archive:
        report = json.loads(read(a.archive/"report.json",1<<20,REPORT))
        observed = read(a.archive/"observed.bin",1<<20)
        denied = read(a.archive/"denied.bin",1<<20)
        binary = report["executable"]
    else:
        check(a.object and a.gmp,"supply --object and --gmp")
        raw,binary = trials.setup.native.run(a.packet,a.object,a.gmp.resolve(),
                                             a.clang.resolve(),driver,inputs)
        end = (len(rows)+1)*42*8
        denied,observed = raw[:end],raw[end:]
    verify(labels,expected,observed,denied)
    for index,label in ((0,"predicate bit"),(31,"upper bits"),(32,"NZCV")):
        changed = observed[:index]+bytes([observed[index]^1])+observed[index+1:]
        try:
            verify(labels,expected,changed,denied)
        except ValueError:
            edits[label] += 1
            continue
        raise ValueError("accepted "+label)
    data = {"driver.c":driver,"observed.bin":observed,"denied.bin":denied,
            "rows.json":proof.serialized(rows),"calls.json":proof.serialized(calls),
            "targets.json":proof.serialized([r["target"] for r in rows])}
    info = dict(vector=vector.REPORT,model=abi.dec.MODEL,signatures=abi.REPORT,
                targets=len(rows),decoders=len({r[1] for r in calls}),calls=len(calls),
                positions=sum(r[6] for r in calls),programs=len({r[4] for r in calls}),
                modes=Counter(r["source"] for r in rows),controls=edits,
                operations=sum(r["cost"][0] for r in rows),paths=sum(r["cost"][1] for r in rows),
                object=trials.setup.native.OBJECT,runtime=runtime,executable=binary,
                native=len(labels),inputs=proof.digest(inputs),disabled=len(rows))
    return files,data,info


def finish(a,files,data,info,logs):
    data.update({k+".lean":src.encode() for k,src in files.items()})
    info.update(audited=proof.validate(files,logs),logs=logs,negative=FALSE,
                files={k:proof.digest(b) for k,b in data.items()})
    data["report.json"] = proof.serialized(info)
    pin = proof.digest(data["report.json"])
    print("Predicate effects",pin,len(files),"modules",info["audited"],"declarations",
          info["targets"],"targets",info["calls"],"sites",info["native"],"native trials")
    check(pin==REPORT,"predicate pin")
    if a.archive:
        check({p.name for p in a.archive.iterdir()}==data.keys(),"predicate inventory")
        for k,b in data.items():
            check(read(a.archive/k,16<<20)==b,"changed "+k)
    else:
        a.out.mkdir(parents=True,exist_ok=False)
        for k,b in data.items():
            (a.out/k).write_bytes(b)


def main():
    p = vector.options(__doc__)
    p.add_argument("--vector",type=Path,required=True)
    p.add_argument("--object",type=Path)
    p.add_argument("--gmp",type=Path)
    p.add_argument("--clang",type=Path,default=Path("/usr/bin/clang"))
    p.add_argument("--jobs",type=int,choices=range(1,5),default=2)
    a = p.parse_args()
    check(bool(a.lean_bin)==bool(a.out),"use --lean-bin with --out")
    files,data,info = prepare(a)
    if a.archive:
        logs = json.loads(read(a.archive/"report.json",1<<20,REPORT))["logs"]
    else:
        with TemporaryDirectory() as tmp:
            work = Path(tmp)/"proof"
            logs = base.dispatch_audit.replay(files,work,a.lean_bin.resolve(),a.jobs)
            proof.reject(work,a.lean_bin.resolve(),IMPORTS,FALSE)
    finish(a,files,data,info,logs)


if __name__=="__main__":
    main()
