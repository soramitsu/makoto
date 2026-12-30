#!/usr/bin/env python3
"""SVE integer vector body qualification and exact reached-call composition."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import sys

import terminal_boot as boot
import operand_proofs as proof
from operand_proofs import abi, base, check, read

REPORT = "ea33f0692943b8ace351d1d3567d0b260b4dba75455205c914b030f8ea49eeb1"
TRIAL_REPORT = "ecd6160584a1bdbf8064dc41367884470671d42488428efebff25735779414b9"
PINS = dict(completion=proof.STAGES["completion"]["report"],selected=proof.STAGES["selected"]["report"])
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


TABLES = proof.HERE/"vector_tables"
STAGES = json.loads((TABLES/"stages.json").read_bytes())


def native(mode,*values):
    return proof.run_checker("reconciliation/vector_tables",[mode],
        [v if isinstance(v,bytes) else proof.serialized(v) for v in values])


def render(stage,rows,calls,programs):
    return native(stage,rows,calls,programs,(TABLES/"Rows.lean.in").read_bytes()).decode()


def candidates(decls,sigs):
    found = set()
    for k in sigs:
        d = decls[k]
        s = " ".join(d.body.split())
        if not (s.startswith("CheckSVEEnabled(); ") and s.count("foreach")==1 and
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
        _,bundle = proof.pinned(inner/key,pin)
        for name,b in bundle.items():
            if name.endswith(".lean"):
                check(files.setdefault(name[:-5],b.decode())==b.decode(),"changed parent "+name)
    return files


def bind(a,rows,doc,sites,files):
    _,cl = proof.pinned(a.operands/"closure",proof.SITE_PARENTS["closure"])
    programs = json.loads(cl["programs.json"])
    _,op = proof.pinned(a.root/"execution-operands",base.REPORT)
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
    _,doc = proof.pinned(a.arm/"compiler/execution-formals",abi.REPORT)
    report,sites = proof.pinned(a.operands/"sites",proof.SITE_REPORT)
    check(report["signatures"]==abi.REPORT and report["model"]==abi.dec.MODEL,"model binding")
    tree = a.packet/"inputs/new/arm-v9.4-a"
    inputs = abi.source.pin.arm(tree,"new")[0]["inputs"]
    sail = {k:read(tree/k,12<<20,p).decode() for k,p in inputs}
    decls,_ = abi.source_syntax(sail)
    model = read(a.arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",512<<20,abi.dec.MODEL)
    spans = abi.census.index(model)
    sigs = json.loads(doc["signatures.json"])
    check(len(sigs)==2573,"changed execution universe")
    rows,examples,inputs = [],[],[]
    for k in candidates(decls,sigs):
        d,c = decls[k],model[spans[k]].decode()
        sig = sigs[k]
        params = sig["parameters"]
        sailTree = vector_source(d.body,d.pattern,params)
        cTree,cost,conversions = vector_generated(k,c,params)
        check("zDecodePredCount(" not in c,"different vector operation "+k)
        inputs.append([params,sig["finite"],sailTree,cTree,conversions])
        digest = proof.digest
        rows.append(dict(target=k,parameters=params,domain=sig["finite"],
                         sailBody=digest(d.body.encode()),cBody=digest(c.encode()),
                         trace=digest(proof.serialized(sailTree)),cost=cost,
                         predicated="P_read(" in d.body))
        examples.append((k,d.body,d.pattern,c,params,sailTree))
    operations = (proof.HERE/"vector_projection/operations.json").read_bytes()
    projected = proof.run_checker("reconciliation/vector_projection",[],[proof.serialized(inputs),operations])
    for row,(source,emitted,machine,placements) in zip(rows,json.loads(projected),strict=True):
        row.update(source=source,emitted=emitted,machine=machine,placements=placements)
    calls,programs = bind(a,rows,doc,sites,files)
    files["VectorEffect"] = (proof.HERE/"VectorEffect.lean").read_text()
    files["VectorEffectRows"] = render("vector",rows,calls,programs)
    files["VectorEffectCompletion"] = (proof.HERE/"VectorEffectCompletion.lean").read_text()
    return files,rows,calls,examples,model


def controls(examples):
    counts = Counter()
    def reject(label,run,before,modified):
        check(modified!=before,"empty mutation")
        try:
            run(modified)
        except (ValueError,KeyError):
            counts[label] += 1
            return
        raise ValueError("accepted mutation "+label)
    for k,s,p,c,params,tree in examples:
        def changed_sail(text):
            check(vector_source(text,p,params)==tree,"source term")
        def changed_c(text):
            check(vector_generated(k,text,params)[0]==tree,"generated term")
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
    files,rows,calls,examples,_ = load(a)
    edits = controls(examples)
    info = dict(model=abi.dec.MODEL,signatures=abi.REPORT,parents=PINS,
                sites=proof.SITE_REPORT,ordinary=base.REPORT,
                targets=len(rows),decoders=len({r[1] for r in calls}),calls=len(calls),
                predicated=sum(r["predicated"] for r in rows),
                positions=sum(r[7] for r in calls),programs=len({r[4] for r in calls}),
                complete=sum(int(r[8]) for r in calls),
                operations=sum(r["cost"][0] for r in rows),paths=sum(r["cost"][2] for r in rows),
                machine=sum(r["machine"][0] for r in rows),
                placements=sum(r["placements"] for r in rows),
                controls=edits)
    return files,dict(targets=[r["target"] for r in rows],rows=rows,calls=calls),info


def ordinary_ranges(rows,calls,programs):
    folder = proof.HERE/"ordinary_ranges"
    kinds = {row["target"]:row["source"] for row in rows}
    selected = [[n,kinds[target],idx,*programs[idx]]
                for n,_,_,target,idx,_,_,ordinary in calls if ordinary]
    return proof.run_checker("reconciliation/ordinary_ranges",[],
        [proof.serialized(selected),(folder/"Ticket.lean.in").read_bytes(),
         (folder/"evidence.json").read_bytes(),(folder/"RemainingRangeRows.lean.in").read_bytes()]).decode()


REMAINING = proof.HERE/"vector_reader/Remaining.json"


def vector_reader(mode,*args):
    return proof.run_checker("reconciliation/vector_reader",[mode],
                             [a if isinstance(a,bytes) else proof.serialized(a) for a in args])


def vector_source(body,pattern,params):
    return proof.freeze(json.loads(vector_reader("vector-s",[body,pattern,params])))


def vector_generated(key,raw,params):
    typ,args,ins = proof.helper_c(key,raw)
    tree,cost,narrow = json.loads(vector_reader("vector-c",[params,typ,args,ins]))
    return proof.freeze(tree),cost,[proof.freeze(x) for x in narrow]


class Predicate:
    """Pass the common C syntax reader's flattened instructions to Makoto."""
    def __init__(self):
        self.TAGS,entries = json.loads(vector_reader("catalog"))
        self.TEMPLATES = {body:name for name,_,body in entries}
        self.CMP = {name for name,family,_ in entries if family=="comparison"}
        self.LOGIC = {name for name,family,_ in entries if family=="logic"}

    def source(self,body,pattern,params):
        return vector_reader("source",[body,pattern,params]).decode()

    def generated(self,key,raw,params):
        text = vector_reader("prepare",raw.encode()).decode()
        typ,args,ins = proof.helper_c(key,text)
        return tuple(json.loads(vector_reader("generated",[params,typ,args,ins])))


class Remaining:
    def source(self,pattern,body):
        return vector_reader("source-sve",[pattern,body],REMAINING.read_bytes()).decode()

    def generated(self,key,raw,sig):
        data = vector_reader("prepare-sve",raw.encode())
        check(data[:1] in (b"0",b"1"),"missing store mode")
        typ,args,ins = proof.helper_c(key,data[1:].decode())
        row = [sig["parameters"],typ,args,ins,data[:1]==b"1",sig["finite"].get("imm")]
        return tuple(json.loads(vector_reader("generated-sve",row)))


def specialized(a,stage,decoder):
    """Read the pinned parents and replay the independent Sail and C readers."""
    _,doc = proof.pinned(a.arm/"compiler/execution-formals",abi.REPORT)
    _,site = proof.pinned(a.operands/"sites",proof.SITE_REPORT)
    _,closure = proof.pinned(a.operands/"closure",proof.SITE_PARENTS["closure"])
    _,plain = proof.pinned(a.root/"execution-operands",base.REPORT)
    _,parent = proof.pinned(a.vector,REPORT)
    for k,text in modules(a.inner).items():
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
    predicate = stage=="predicate"
    if predicate:
        enum = ", ".join("zCmp_"+k for k in decoder.TAGS)
        check(("\nenum zSVECmp { "+enum+" };\n").encode() in model,"C comparison order")
        tags = ", ".join("Cmp_"+k for k in decoder.TAGS)
        check("enum SVECmp = {"+tags+"}" in tree["src/v8_base.sail"].splitlines(),"Sail comparison order")
        selected = sorted(k for k in sigs if " ".join(decls[k].body.split()) in decoder.TEMPLATES)
    else:
        selected = sorted("zexecute_"+k for k in OUTSIDE)
    check(old.isdisjoint(selected),"overlapping vector families")
    rows,examples = [],[]
    for k in selected:
        s,c = decls[k],model[ix[k]].decode()
        params = sigs[k]["parameters"]
        if predicate:
            a0 = decoder.source(s.body,s.pattern,params)
            a1,count,branches = decoder.generated(k,c,params)
        else:
            a0 = decoder.source(s.pattern,s.body)
            a1,(count,branches) = decoder.generated(k,c,sigs[k])
        check(a0==a1,"different transfer "+k)
        rows.append(dict(target=k,source=a0,emitted=a1,parameters=params,
                         domain=sigs[k]["finite"],cost=[count,branches],
                         sailBody=proof.digest(s.body.encode()),cBody=proof.digest(c.encode())))
        examples.append((k,s,c,params if predicate else sigs[k],a0))
    programs = closure["programs.json"]
    calls = json.loads(native("select-"+stage,rows,site["labels.json"],site["sites.json"],
                              plain["positions.json"],programs))
    family = stage.title()+"Effect"
    files[family] = (proof.HERE/(family+".lean")).read_text()
    files[family+"Rows"] = render(stage,rows,calls,programs)
    if predicate:
        files["PredicateEffectCompletion"] = files["VectorEffectCompletion"].replace(
            "VectorEffect","PredicateEffect")
    else:
        native("extension-guards",rows,tree["src/instrs64_sve.sail"].encode())
        files["RemainingRangeRows"] = ordinary_ranges(rows,calls,json.loads(programs))
        for name in ("RemainingEffectCompletion","RemainingRanges","RemainingBound","RemainingSelectors"):
            files[name] = (proof.HERE/(name+".lean")).read_text()
    return files,rows,calls,examples,model


def check_changes(stage,decoder,examples):
    predicate = stage=="predicate"
    bodies = [[s.body,c,predicate and op in decoder.CMP,predicate and op in decoder.LOGIC]
              for _,s,c,_,op in examples]
    edits = Counter()
    for line in native("changes-"+stage,bodies).splitlines():
        i,source,label,changed = json.loads(line)
        k,s,_,sig,mode = examples[i]
        try:
            if source:
                value = decoder.source(changed,s.pattern,sig) if predicate else decoder.source(s.pattern,changed)
            else:
                value = decoder.generated(k,changed,sig)[0]
        except (ValueError,KeyError):
            value = None
        check(value!=mode,"unnoticed "+label)
        edits[label] += 1
    return edits


def verify(stage,labels,expected,observed,denied):
    if stage=="vector":
        return json.loads(native("verify-vector",labels,expected,observed,denied))
    native("verify-"+stage,[len({r[0] for r in labels}),len(labels)],expected,observed,denied)


TRIALS = proof.HERE/"predicate_trials"


def trial_harness(stage,model,rows):
    mode,body = {"vector":("full-harness","VECTOR.c.in"),
                 "remaining":("vector-harness","VECTOR.c.in")}.get(stage,("harness","BODY.c.in"))
    return proof.run_checker("reconciliation/predicate_trials",[mode],
        [proof.serialized(rows),model,boot.reset.abi(model).encode(),
         proof.COUNT_ABI,proof.COUNT_PRE,(TRIALS/body).read_bytes(),proof.COUNT_TRAPS])


def trial_records(stage,rows):
    mode,n,request,answer = {
        "vector":("vector",27540,1152,256),
        "predicate":("cases",7440,1248,40),
        "search":("search",5120,1248,40),
        "remaining":("remaining",4800,1152,256),
    }[stage]
    raw = proof.run_checker("reconciliation/predicate_trials",[mode],[proof.serialized(rows)])
    header,body = raw.split(b"\n",1)
    check(len(body)==n*(request+answer),"trial framing")
    info = json.loads(header)
    if stage!="search":
        check(len(info)==n,"trial count")
        info = list(map(tuple,info))
    return body[:n*request],body[n*request:],info


SEARCH_PLAN = (proof.HERE/"effect_programs/pnext.json").read_bytes()
SEARCH = json.loads(SEARCH_PLAN)


def search_reader(mode,*items):
    data = [v if isinstance(v,bytes) else proof.serialized(v) for v in items]
    return proof.run_checker("reconciliation/effect_programs",["search-"+mode],[SEARCH_PLAN,*data])


def search_driver(model,sig):
    row = json.loads(search_reader("driver",sig))
    return trial_harness("search",model,[row])


def search_program(sig,sail,c,lean):
    import effect_graph as graph

    def project(text,generated):
        block = graph.body(text,generated)
        search_reader("c" if generated else "sail",block,text.encode())
        return graph.project(sig,SEARCH["reads"],SEARCH["flags"],block,generated).normalized

    src,dst = project(sail,False),project(c,True)
    check(src==dst,"unmatched bodies")
    symbols,actions = json.loads(search_reader("bind",src,lean))
    changed = json.loads(search_reader("edits",sail.encode(),c.encode()))
    for (generated,before,_),text in zip(SEARCH["mutations"],changed,strict=True):
        try:
            search_reader("bind",project(text,generated),lean)
        except ValueError:
            continue
        raise ValueError("accepted edit "+before)
    return dict(sail=src,generated=dst,symbols=symbols,actions=actions,mutations=SEARCH["mutations"])


def run_search(a):
    import effect_graph as graph
    check(bool(a.out)==bool(a.lean_bin),"use --lean-bin with --out")
    sigs,labels,source,bodies = graph.inputs(a)
    k = SEARCH["target"]
    sig = sigs[k]
    sve = [[name,source[name],bodies[name]] for name,v in sigs.items()
           if v["file"]=="src/instrs64_sve.sail"]
    _,doc = proof.pinned(a.arm/"compiler/execution-formals",abi.REPORT)
    calls = json.loads(doc["sites.json"])[SEARCH["decoder"]]["calls"]
    selected = json.loads(search_reader("inventory",[sve,sig,labels,calls]))
    files = {name:(proof.HERE/(name+".lean")).read_text() for name in ("EffectProgram","EffectSearch")}
    sail,c = source[k],bodies[k]
    tables = search_program(sig,sail,c,files["EffectSearch"].encode())
    tables.update(labels=selected,arguments=calls,targets=[k])
    model = read(a.arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",512<<20,abi.dec.MODEL)
    driver = search_driver(model,sig)
    inputs,expected,outcomes = trial_records("search",sig["finite"])
    runtime = base.runtime(a.packet)
    if a.archive:
        observed = read(a.archive/"observed.bin",1<<20)
        binary = json.loads(read(a.archive/"report.json",1<<20,SEARCH["report"]))["executable"]
    else:
        check(a.object and a.gmp,"supply the fixed --object and --gmp")
        observed,binary = boot.run(a.packet,a.object,a.gmp.resolve(),a.clang.resolve(),driver,inputs)
    offsets = json.loads(native("verify-search",expected,observed))
    info = dict(target=k,model=abi.dec.MODEL,join=proof.JOIN_REPORT,signatures=abi.REPORT,
                sail=proof.digest(sail.encode()),c=proof.digest(c.encode()),sites=len(calls),
                arguments=sum(len(x[1]) for x in calls),expressions=37,changes=len(tables["mutations"]),
                native=5120,disabled=1,outcomes=outcomes,inputs=proof.digest(inputs),
                object=boot.OBJECT,runtime=runtime,executable=binary,edits=offsets)
    print("Packed trials",outcomes,flush=True)
    proof.seal(a,SEARCH["report"],files,tables,info,SEARCH["imports"],SEARCH["negative"],
               {"observed.bin":observed,"driver.c":driver})


def run_trials(a):
    parent,bundle = proof.pinned(a.vector,REPORT)
    rows = json.loads(bundle["rows.json"])
    check(parent["model"]==abi.dec.MODEL and len(rows)==parent["targets"]==281,
          "different proof inputs")
    model = read(a.arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",512<<20,abi.dec.MODEL)
    driver = trial_harness("vector",model,rows)
    runtime = base.runtime(a.packet)
    inputs,expected,labels = trial_records("vector",rows)
    if a.archive:
        program = json.loads(read(a.archive/"report.json",1<<20,TRIAL_REPORT))["executable"]
        trapped = read(a.archive/"traps.bin",1<<20)
        observed = read(a.archive/"observed.bin",16<<20)
    else:
        check(a.object and a.gmp,"--out needs --object and --gmp")
        raw,program = boot.run(a.packet,a.object,a.gmp.resolve(),a.clang.resolve(),driver,inputs)
        border = (len(rows)+1)*42*8
        trapped,observed = raw[:border],raw[border:]
    results = verify("vector",labels,expected,observed,trapped)
    check(results["targets"]==len(rows),"incomplete trials")
    data = {"traps.bin":trapped,"observed.bin":observed,"driver.c":driver}
    report = dict(results,vector=REPORT,model=abi.dec.MODEL,object=boot.OBJECT,
                  calls=len(labels),disabled=len(rows),inputs=proof.digest(inputs),
                  runtime=runtime,executable=program,files={k:proof.digest(b) for k,b in data.items()})
    data["report.json"] = proof.serialized(report)
    print("Vector native",proof.digest(data["report.json"]),len(labels),"enabled,",
          len(rows),"disabled,",len(results["controls"]),"controls")
    proof.publish(a,TRIAL_REPORT,data)


def observe(a,stage):
    predicate = stage=="predicate"
    if predicate:
        decoder = Predicate()
    else:
        decoder = Remaining()
    files,rows,calls,examples,model = specialized(a,stage,decoder)
    edits = check_changes(stage,decoder,examples)
    driver = trial_harness(stage,model,rows)
    inputs,expected,labels = trial_records(stage,rows)
    runtime = base.runtime(a.packet)
    if a.archive:
        report = json.loads(read(a.archive/"report.json",1<<20,STAGES[stage]["report"]))
        observed = read(a.archive/"observed.bin",1<<20 if predicate else 2<<20)
        denied = read(a.archive/"denied.bin",1<<20)
        binary = report["executable"]
    else:
        check(a.object and a.gmp,"supply --object and --gmp")
        raw,binary = boot.run(a.packet,a.object,a.gmp.resolve(),
                                             a.clang.resolve(),driver,inputs)
        end = (len(rows)+1)*42*8
        denied,observed = raw[:end],raw[end:]
    verify(stage,labels,expected,observed,denied)
    changes = (((0,"predicate bit"),(31,"upper bits"),(32,"NZCV")) if predicate else
               ((0,"low byte"),(255,"high byte"),(len(observed)-1,"last byte")))
    for index,label in changes:
        changed = observed[:index]+bytes([observed[index]^1])+observed[index+1:]
        try:
            verify(stage,labels,expected,changed,denied)
        except ValueError:
            edits[label] += 1
            continue
        raise ValueError("accepted "+label)
    blobs = {"driver.c":driver,"observed.bin":observed,"denied.bin":denied}
    tables = dict(rows=rows,calls=calls,targets=[r["target"] for r in rows])
    info = dict(vector=REPORT,model=abi.dec.MODEL,signatures=abi.REPORT,
                targets=len(rows),decoders=len({r[1] for r in calls}),calls=len(calls),
                positions=sum(r[6] for r in calls),programs=len({r[4] for r in calls}),
                modes=Counter(r["source"] for r in rows),controls=edits,
                operations=sum(r["cost"][0] for r in rows),paths=sum(r["cost"][1] for r in rows),
                object=boot.OBJECT,runtime=runtime,executable=binary,
                native=len(labels),inputs=proof.digest(inputs),disabled=len(rows))
    if not predicate:
        info["complete"] = sum(r[7] for r in calls)
    return files,tables,info,blobs


def options(doc):
    p = proof.parser(doc)
    for name in ("operands","inner"):
        p.add_argument("--"+name,type=Path,required=True)
    return p


def main():
    trials = "--run-trials" in sys.argv[1:]
    search = "--run-search" in sys.argv[1:]
    if trials or search:
        p = argparse.ArgumentParser(description="Compare SVE transfers with the fixed object.")
        p.add_argument("--run-search" if search else "--run-trials",action="store_true",required=True)
        if search:
            p.add_argument("--inner",type=Path,required=True)
            p.add_argument("--lean-bin",type=Path)
        for name in ("packet","arm"):
            p.add_argument("--"+name,type=Path,required=True)
        mode = p.add_mutually_exclusive_group(required=True)
        mode.add_argument("--archive",type=Path)
        mode.add_argument("--out",type=Path)
    else:
        p = options(__doc__)
        stages = p.add_mutually_exclusive_group()
        for stage in STAGES:
            stages.add_argument("--run-"+stage,dest="stage",action="store_const",const=stage)
        p.add_argument("--jobs",type=int,choices=range(1,5),default=2)
    if not search:
        p.add_argument("--vector",type=Path,required=trials)
    p.add_argument("--object",type=Path)
    p.add_argument("--gmp",type=Path)
    p.add_argument("--clang",type=Path,default=Path("/usr/bin/clang"))
    a = p.parse_args()
    if search:
        return run_search(a)
    if trials:
        return run_trials(a)
    if bool(a.stage)!=bool(a.vector):
        p.error("use --vector with --run-predicate or --run-remaining")
    check(bool(a.lean_bin)==bool(a.out),"use --lean-bin with --out")
    if a.stage:
        stage = STAGES[a.stage]
        files,tables,info,blobs = observe(a,a.stage)
        label = "Predicate effects" if a.stage=="predicate" else "Remaining vector effects"
        proof.seal(a,stage["report"],files,tables,info,stage["imports"],stage["negative"],blobs,
                   jobs=a.jobs,label=label,details=(info["targets"],"targets",info["calls"],"sites",
                                                info["native"],"native trials"))
    else:
        files,tables,info = audit(a)
        proof.seal(a,REPORT,files,tables,info,IMPORTS,NEGATIVE,jobs=a.jobs,label="Vector effects",
                   details=(info["targets"],"targets",info["calls"],"sites",info["positions"],"arguments"))


if __name__=="__main__":
    main()
