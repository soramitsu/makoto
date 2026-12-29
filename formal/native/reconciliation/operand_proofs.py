"""Replay the new operand proofs and authenticate their exact inputs."""
import argparse
from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
import sys
import subprocess
from tempfile import TemporaryDirectory

from execution_dimensions import check, read, parent as base

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from core_binding import run_checker
sys.path.pop(0)


def parser(doc):
    p = argparse.ArgumentParser(description=doc)
    for name in ("packet","arm","root"):
        p.add_argument("--"+name,type=Path,required=True)
    dest = p.add_mutually_exclusive_group(required=True)
    dest.add_argument("--archive",type=Path)
    dest.add_argument("--out",type=Path)
    p.add_argument("--lean-bin",type=Path)
    return p


def serialized(value):
    return (json.dumps(value,sort_keys=True,separators=(",",":"))+"\n").encode()


def digest(data):
    return sha256(data).hexdigest()


def native(mode, first, second):
    return run_checker("reconciliation/operand_audit", [mode], [first.encode(),second.encode()])


def write_checker(mode,rows):
    return run_checker("reconciliation/write_traces",[mode],[serialized(rows)])


def freeze(value):
    return tuple(map(freeze,value)) if isinstance(value,list) else value


def helper_c(key,text):
    """Read one generated definition and resolve its local labels in Makoto."""
    data = run_checker("reconciliation/helper_syntax",[],[key.encode(),text.encode()])
    return freeze(json.loads(data))


def projected(histories):
    rows = json.loads(write_checker("project",histories))
    check(len(rows)==len(histories),"missing write projection")
    return [(freeze(t),sorted(keys)) for t,keys in rows]


def contracts(expressions):
    replies = json.loads(write_checker("contracts",expressions))
    check(len(replies)==len(expressions),"missing reply inventory")
    return [sorted(names) for names in replies]


def expressions(mode,rows):
    keys,lean = write_checker(mode,rows).split(b"\n",1)
    refs = {freeze(term):f"e{i}" for i,term in enumerate(json.loads(keys))}
    return refs,lean.decode()


def validate(files,logs):
    check(logs.keys() == files.keys(),"proof module inventory")
    claims = 0
    for name,raw in files.items():
        try:
            claims += int(native("audit",raw,logs[name]))
        except ValueError as exc:
            raise ValueError("invalid proof dependencies in "+name) from exc
    return claims


def reject(root,lean,imports,controls):
    claims = list(controls)
    check(all("\n" not in s and "\r" not in s for s in claims),"multi-line control")
    header, source = native("examples",imports.strip(),"\n".join(claims)).split(b"\n",1)
    (root/"False.lean").write_bytes(source)
    r = subprocess.run([lean/"lean","-j1","False.lean"],cwd=root,text=True,
                       env=dict(os.environ,LEAN_PATH=str(root),LEAN_NUM_THREADS="1"),
                       stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    check(r.returncode == 1,"unexpected Lean exit\n"+r.stdout[:1500])
    try:
        native("diagnostics",f"{int(header)} {len(claims)}",r.stdout)
    except ValueError as exc:
        raise ValueError("unexpected negative replay\n"+r.stdout[:1500]) from exc


def seal(args,pin,files,tables,report,imports,controls,blobs=None,*,jobs=1,label=None,details=()):
    check(bool(args.lean_bin) == bool(args.out),"use --lean-bin with --out")
    if args.archive:
        logs = json.loads(read(args.archive/"report.json",1<<20,pin))["logs"]
    else:
        with TemporaryDirectory() as tmp:
            root,lean = Path(tmp).resolve()/"proof",args.lean_bin.resolve()
            logs = base.dispatch_audit.replay(files,root,lean,jobs)
            reject(root,lean,imports,controls)
    data = {k+".json":serialized(v) for k,v in tables.items()}
    data.update({name+".lean":s.encode() for name,s in files.items()})
    if blobs:
        check(not data.keys() & blobs.keys(),"duplicate filename")
        data.update(blobs)
    report.update(logs=logs,audited=validate(files,logs),negative=controls,
                  files={k:digest(v) for k,v in data.items()})
    data["report.json"] = serialized(report)
    identity = digest(data["report.json"])
    if label:
        print(label,identity,len(files),"modules",report["audited"],"declarations",*details,flush=True)
    else:
        print("Report",identity,report["audited"],"declarations",flush=True)
    publish(args,pin,data)


def publish(args,pin,data):
    check(digest(data["report.json"]) == pin,"different proof report")
    if args.archive:
        check(set(p.name for p in args.archive.iterdir()) == data.keys(),"archive inventory")
        for k,v in data.items():
            check(read(args.archive/k,16<<20) == v,"changed "+k)
    else:
        args.out.mkdir(parents=True,exist_ok=False)
        for k,v in data.items():
            (args.out/k).write_bytes(v)


AUDIT = HERE/"operand_audit"
STAGES = json.loads((AUDIT/"stages.json").read_bytes())


REPLY_REPORT = STAGES["replies"]["report"]
LENGTH_REPORT = STAGES["lengths"]["report"]
JOIN_REPORT = STAGES["join"]["report"]
SITE_REPORT = STAGES["sites"]["report"]
SITE_PARENTS = STAGES["sites"]["parents"]


def site_inputs(args,parents):
    import execution_dimensions as dims
    from execution_dimensions import abi
    records = {}
    for key,pin in parents.items():
        report,raw = dims.pinned(getattr(args,key),pin)
        check(report["model"] == abi.dec.MODEL,"model")
        if key == "entry":
            check(report["parents"].items() >= (SITE_PARENTS.items() - {("entry",pin)}),
                  "incompatible proof modules")
        records[key] = raw
    _,source = dims.pinned(args.arm/"compiler/execution-formals",abi.REPORT)
    return records,source["sites.json"],abi.dec.MODEL


def site_modules(stage,plan,records):
    inherited = [(key[:-5],raw.decode()) for parent in records.values()
                 for key,raw in parent.items() if key.endswith(".lean") and
                 (stage != "closure" or key != "DimensionRows.lean")]
    local = [(key,(HERE/(key+".lean")).read_text()) for key in plan["local"]]
    return combine(stage,inherited,local)


SCALAR_TEMPLATES = HERE/"scalar_forms/guards.json"
TRIALS = HERE/"operand_trials"


def trial_driver(kind,model,abi,*extra):
    return run_checker("reconciliation/operand_trials",[kind+"-c"],[
        (TRIALS/"expected.json").read_bytes(),model,abi.encode(),
        (TRIALS/(kind+".c.in")).read_bytes(),*extra])


def scalar_driver(packet,arm,root):
    from execution_dimensions import abi
    import terminal_boot as driver
    tree = packet/"inputs/new/arm-v9.4-a"
    pins = abi.source.pin.arm(tree,"new")[0]["inputs"]
    text = "\n".join(read(tree/name,12<<20,pin).decode() for name,pin in pins)
    model = read(arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",512<<20,abi.dec.MODEL)
    check(abi.dec.MODEL == driver.MODEL,"object model mismatch")
    spans = abi.census.index(model)
    ids = scalar_helpers(text,model,spans)
    body = model[spans["zCurrentInstrSet"]]
    abi.census.correspond((TRIALS/"select.c.in").read_bytes(),body)
    ids["zCurrentInstrSet"] = digest(body)
    features = json.loads(read(root/"feature-bank/report.json",1<<20,driver.FEATURES))
    check(features["model"] == abi.dec.MODEL and digest(model[spans["zIsFeatureImplemented"]])
          == features["fragments"]["zIsFeatureImplemented"],"feature inputs")
    source = trial_driver("scalar",model,driver.reset.abi(model),text.encode(),
                          serialized(features["features"]))
    return source,ids


def scalar_answers():
    raw = run_checker("reconciliation/operand_trials",["answers"],
                      [(TRIALS/"ScalarTrialAnswers.lean.in").read_bytes()])
    header,payload = raw.split(b"\n",1)
    report,scans,runs = json.loads(header)
    end = 8*report["observations"]
    files = {k:(HERE/(k+".lean")).read_text() for k in STAGES["trials"]["local"]}
    files["ScalarTrialAnswers"] = payload[end:].decode()
    return payload[:end],files,report,{"scans.json":serialized(scans),"routes.json":serialized(runs)}


def scalar_compare(actual,expected):
    run_checker("reconciliation/operand_trials",["compare"],[actual,expected])


def scalar_trials(args,plan):
    from execution_dimensions import abi
    import terminal_boot as driver
    source,ids = scalar_driver(args.packet,args.arm,args.root)
    expected,files,summary,data = scalar_answers()
    with TemporaryDirectory() as tmp:
        lib = Path(tmp)/"lib"
        driver.gen.stage_library(args.packet/"inputs/releases/sail-0.19.tbz",lib)
        for name,pin in driver.reset.NEW_RUNTIME.items():
            driver.reset.checked(lib/name,pin)
    if args.archive:
        archived = json.loads(read(args.archive/"report.json",1<<20,plan["report"]))
        raw = read(args.archive/"observed.bin",1<<20)
        program = archived["executable"]
    else:
        raw,program = driver.run(args.packet,args.object,args.gmp.resolve(),
                                 (args.clang or Path("/usr/bin/clang")).resolve(),source,b"")
    scalar_compare(raw,expected)
    if args.lean_bin:
        with TemporaryDirectory() as tmp:
            logs = base.dispatch_audit.replay(files,Path(tmp)/"proof",args.lean_bin.resolve(),1)
        checked = validate(files,logs)
        check(checked == 61,"proof dependencies")
        print("Lean and leanchecker verified",checked,"declarations.")
    data.update({"scalar.c":source,"observed.bin":raw})
    data.update({k+".lean":v.encode() for k,v in files.items()})
    summary.update(model=abi.dec.MODEL,object=driver.OBJECT,features=driver.FEATURES,
                   runtime=driver.reset.NEW_RUNTIME,executable=program,bodies=ids,
                   files={k:digest(v) for k,v in data.items()})
    data["report.json"] = serialized(summary)
    publish(args,plan["report"],data)
    print("Checked 112 scans, 15872 instruction and IT replies each, one MemOp choice"
          " and 21 negative controls.",plan["report"])


def scalar_scan(high):
    name = "zHighestSetBit" if high else "zLowestSetBit"
    helpers = json.loads(SCALAR_TEMPLATES.read_bytes())["helpers"]
    return next(template for key,template,*_ in helpers if key == name)


def scalar_match(expected,actual,*mutations):
    from execution_dimensions import abi
    abi.census.correspond(expected.encode(),actual.encode())
    for changed in mutations:
        try:
            abi.census.correspond(expected.encode(),changed.encode())
        except ValueError:
            continue
        raise ValueError("accepted changed scalar C body")
    return digest(actual.encode())


def scalar_helpers(text,model,spans):
    templates = SCALAR_TEMPLATES.read_bytes()
    offsets = {k:(spans[k].start,spans[k].stop) for k,*_ in json.loads(templates)["helpers"]}
    pairs = run_checker("reconciliation/scalar_forms",["helpers"],
                        [text.encode(),model,serialized(offsets),templates])
    ids = {}
    for name,*streams in json.loads(pairs):
        body = scalar_match(*streams)
        if name:
            ids[name] = body
    return ids


def scalar_guard(gate,sail,code,controls=False):
    data = run_checker("reconciliation/scalar_forms",["guard"],
                       [serialized([gate,sail,code,controls]),SCALAR_TEMPLATES.read_bytes()])
    error,*streams = json.loads(data)
    return gate,error,scalar_match(*streams)


def scalar_proofs(args,plan):
    import execution_dimensions as dims
    import scalar_inputs as reader
    bodies,source,records = {},{},[]
    def inspect(text,model,spans):
        bodies.update(scalar_helpers(text,model,spans))
    for k,refs,fields,sail,c,params in reader.inputs(args.packet,args.arm,args.root,inspect):
        definitions = {}
        locals_ = reader.bindings(sail,c,fields,refs,definitions)
        positions = [[i,j,x,y,a,*params[j][2:],
                      sail.bindings.get(x)==["undefined"] or x in sail.initial]
                     for i,j,x,y,_,a,_ in refs]
        records.append([k,fields,definitions,locals_,positions])
        source[k] = sail.text,c.text
    inputs = serialized([reader.CONSTANTS,records])
    raw = run_checker("reconciliation/scalar_forms",["catalog"],[inputs])
    summary,lean = raw.split(b"\n",1)
    report,tables,gates = json.loads(summary)
    tables["guards"] = {k:scalar_guard(gate,*source[k],controls=True) for k,gate in gates.items()}
    report.update(bodies=bodies,mutations=2*len(gates)+len(bodies),
                  model=dims.abi.dec.MODEL,signatures=dims.abi.REPORT,
                  operands=base.REPORT,dimensions=dims.REPORT,runtime=base.values.runtime(args.packet))
    files = {k:(HERE/(k+".lean")).read_text() for k in plan["local"]}
    _,parent = dims.pinned(args.root/"execution-operands",base.REPORT)
    check(files["ExecutionOperands"].encode() == parent["ExecutionOperands.lean"],"parent module")
    files["ScalarCorpus"] = lean.decode()
    seal(args,plan["report"],files,tables,report,plan["imports"],plan["negative"])
    print("Checked 2,666 positions, 201 typed expressions, 576 local selectors and 40 immediate tests.")


def arithmetic_proofs(args,plan):
    import execution_writes as writes
    from execution_dimensions import abi, pinned

    report,parent = pinned(args.writes,writes.REPORT)
    meta,extended = pinned(args.replies,REPLY_REPORT)
    operands,_ = pinned(args.root/"execution-operands",base.REPORT)
    runtime = base.values.runtime(args.packet)
    check(meta["writes"] == writes.REPORT and report["model"] == meta["model"] == abi.dec.MODEL
          and runtime == operands["runtime"],"wrong arithmetic parents")
    traces = json.loads(parent["traces.json"])
    elisions = sorted(freeze(x) for x,_ in report["elisions"])
    keys,table = write_checker("writes",[traces,elisions]).split(b"\n",1)
    check(table == parent["ExecutionWritesRows.lean"] == extended["ExecutionWritesRows.lean"],
          "wrong expression identifiers")
    inputs = [traces,json.loads(parent["bindings.json"]),json.loads(keys)]
    summary,source = write_checker("ranges",inputs).split(b"\n",1)
    stats,products,shifts = json.loads(summary)
    model = read(args.arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",512<<20,abi.dec.MODEL)
    spans = abi.census.index(model)
    gmp = []
    for key,index in sorted(shifts):
        lines = writes.values.paths.prepare(model[spans[key]].decode()).splitlines()
        gmp.append([key,index,lines[index]])
    write_checker("range-source",[runtime["functions"]["shl_int"],[r[2] for r in gmp]])
    stats.update(model=abi.dec.MODEL,writes=writes.REPORT,replies=REPLY_REPORT,
                 operands=base.REPORT,gmp=gmp,controls=plan["controls"])
    files = {k[:-5]:v.decode() for k,v in extended.items() if k.endswith(".lean")}
    files.update({k:(HERE/(k+".lean")).read_text() for k in plan["local"]})
    files["ExecutionWriteArithmeticRows"] = source.decode()
    operand_delivery(args,plan["report"],stats,products,files,
                     "Checked 4,840 integer writes and all 26 guarded arithmetic terms.")


def closure_proofs(args,plan):
    import execution_dimensions as dims
    from execution_dimensions import abi
    records = {}
    paths = [("parent",args.root/"execution-operands",base.REPORT),
             ("dimensions",args.root/"execution-dimensions",dims.REPORT)]
    paths.extend((key,getattr(args,key),pin) for key,pin in plan["parents"].items())
    for key,path,pin in paths:
        report,records[key] = dims.pinned(path,pin)
        check(report["model"]==abi.dec.MODEL and report["signatures"]==abi.REPORT,"wrong compiler model")
    files = site_modules("closure",plan,records)
    _,formals = dims.pinned(args.arm/"compiler/execution-formals",abi.REPORT)
    parent = json.loads(records["parent"]["positions.json"])
    scalar,writes,helpers = (records[k] for k in ("scalar","writes","helpers"))
    def array(*items):
        return b"["+b",".join(items)+b"]"
    selectors = array(scalar["instances.json"],scalar["forms.json"],scalar["locals.json"],
                      writes["prefixes.json"],writes["locals.json"])
    rules = array(serialized(dims.open_positions(args.arm,args.root)),
                  scalar["positions.json"],writes["positions.json"],helpers["positions.json"],
                  helpers["choices.json"],helpers["deterministic.json"],helpers["rules.json"],
                  writes["bindings.json"],selectors)
    inputs = array(rules,serialized(parent["rows"]),json.dumps(parent["calls"]).encode(),
                   records["dimensions"]["dimensions.json"],formals["sites.json"])
    raw = run_checker("reconciliation/operand_catalog",["complete"],[
        inputs,files["ExecutionRows"].encode(),(HERE/"operand_catalog/OperandCorpus.lean.in").read_bytes()])
    header,source = raw.split(b"\n",1)
    tables,report = json.loads(header)
    files["OperandCorpus"] = source.decode()
    report.update(model=abi.dec.MODEL,operands=base.REPORT,signatures=abi.REPORT,
                  dimensions=dims.REPORT,parents=plan["parents"])
    print("Composed",report["programs"],"ordered programs for",report["calls"],"calls",flush=True)
    seal(args,plan["report"],files,tables,report,plan["imports"],plan["negative"])
    print("Checked",report["positions"],"positions across",report["targets"],"targets.")


def entry_proofs(args,plan):
    records,sites,model = site_inputs(args,plan["parents"])
    files = site_modules("entry",plan,records)
    closure,condition = records["closure"],records["condition"]
    raw = run_checker("reconciliation/ordered_sites",["--entry"],[
        closure["calls.json"],closure["programs.json"],condition["gates.json"],
        records["scalar"]["forms.json"],sites,condition["uses.json"],
        records["writes"]["bindings.json"],records["writes"]["locals.json"],
        records["carry"]["positions.json"],records["replies"]["positions.json"]])
    uses,coverage = json.loads(raw)
    report = dict(model=model,parents=plan["parents"],coverage=coverage,
                  positions=len(uses),modules=len(files))
    seal(args,plan["report"],files,{"uses":uses},report,plan["imports"],plan["negative"])
    print("Checked",len(files),"modules, 584 write arguments, 5 vector reads and 1,078 conditional calls.")


def ordered_sites(args):
    from execution_dimensions import abi
    records,source,model = site_inputs(args,SITE_PARENTS)
    closure = records["closure"]
    data = run_checker("reconciliation/ordered_sites",[],[
        closure["calls.json"],closure["programs.json"],closure["locations.json"],
        records["writes"]["traces.json"],records["condition"]["gates.json"],
        records["scalar"]["forms.json"],source,
        (HERE/"ordered_sites/OrderedSites.lean.in").read_bytes()])
    header,lean = data.split(b"\n",1)
    labels,sites,states = json.loads(header)
    files = {k[:-5]:v.decode() for k,v in records["entry"].items() if k.endswith(".lean")}
    files["OperandSites"] = (HERE/"OperandSites.lean").read_text()
    files["OrderedSites"] = lean.decode()
    info = dict(parents=SITE_PARENTS,model=model,signatures=abi.REPORT,
                conditions=dict(write=404,outer_only=674),programs=4821,calls=len(sites),it=len(states))
    return files,dict(labels=labels,sites=sites,it=states),info


def selector(mode,rows):
    return json.loads(run_checker("reconciliation/length_selectors",[mode],[serialized(rows)]))


def selector_input(body,code,pruned):
    import execution_writes_paths as paths
    lines = paths.prepare(code).splitlines()
    labels = []
    if pruned:
        code,labels = selector("reduce",[code,lines])
        lines = paths.prepare(code).splitlines()
    sources = [l.strip().removesuffix(";") for l in body.strip().splitlines()]
    lexical = [p for p,_,_ in paths.source_paths(body)["#calls"]]
    guards = list(paths.c_paths(lines).values())
    reads = [code.count("zCurrent"+key+"_read(UNIT);") for key in ("VL","SVL")]
    return [sources,lexical,lines,guards,len(pruned),labels,reads+[body.strip().splitlines()[0]]],code


def selector_history(body,code,fields,record,alias):
    import execution_writes_values as values
    from execution_dimensions import abi
    kind = record["mode"]
    if kind in ("VL","SVL"):
        return None,None
    first = record["emitted"]["at"]
    ctx = values.Context(body,code,fields,{})
    if kind=="insert":
        _,_,guard = scalar_guard("imm5",body,code)
        return selector("history",[kind,fields["zimm4"],fields["zimm5"],guard,
                                   ctx.sail.expression("size"),ctx.sail.expression("esize"),
                                   ctx.c.tree("zesizze",first),ctx.project("idxdsize","zidxdsizze",0)])
    key = record["source"]["key"]
    name = abi.encode(key)
    writes = [[s,c,erased] for _,s,c,_,_,erased in ctx.entries(key,name,0)]
    shadow, = ctx.c.rows[alias]
    (trace,needs), = projected([(ctx.project(key,name,0),("integer",))])
    return selector("history",[kind,key,name,alias,first,record["source"]["at"],record["gated"],
                               writes,[shadow.operation,shadow.operands,shadow.line],
                               len(ctx.sail.copies[key]),any("&"+name in l for l in ctx.c.lines),
                               trace,needs])


def selector_batch(samples):
    messages = [selector_input(body,code,pruned) for body,code,_,pruned in samples]
    records = selector("records",[m[0] for m in messages])
    for (body,_,fields,_),(_,code),(record,alias,left,right) in zip(samples,messages,records,strict=True):
        trace,record["origin"] = selector_history(body,code,fields,record,alias)
        yield record,trace,left,right


def selector_helpers(text,model,spans):
    import terminal_boot
    from execution_dimensions import abi
    source = text.encode()
    inventory = terminal_boot.flag("features",source)
    terminal_boot.flag("current",source,inventory)
    wrappers = json.loads(inventory)[2]
    low = next(s for s in json.loads(SCALAR_TEMPLATES.read_bytes())["sail"]
               if s.startswith("function LowestSetBit "))
    check(wrappers["HaveSME"]==233 and text.count(low)==1,"SME or scan binding")
    templates = [terminal_boot.flag("template",inventory,str(i).encode())
                 for i in (len(wrappers),list(wrappers).index("HaveSME"))]
    templates.append(scalar_scan(False).encode())
    names = ("zCurrentVL_read","zHaveSME","zLowestSetBit")
    code = {name:model[spans[name]] for name in names}
    for key,template in zip(names,templates,strict=True):
        abi.census.correspond(template,code[key])
    return {k:digest(v) for k,v in code.items()}


def selector_controls(samples):
    edits = json.loads((HERE/"length_selectors/edits.json").read_bytes())
    checks = []
    for label,mode,side,changed in selector("mutations",[samples,edits]):
        sample = list(samples[mode])
        sample[side] = changed
        try:
            next(selector_batch([sample]))
        except (ValueError,IndexError,KeyError,StopIteration):
            checks.append(label)
        else:
            raise ValueError("accepted change "+label)
    return checks


def length_projection(packet,arm,root,operands):
    import execution_dimensions as dims
    import execution_writes_paths as paths
    from execution_dimensions import abi
    parent,bound = dims.pinned(operands/"sites",SITE_REPORT)
    check(parent["model"]==abi.dec.MODEL and parent["signatures"]==abi.REPORT,
          "wrong site parent")
    order,control = [json.loads(bound[key+".json"]) for key in ("labels","sites")]
    offsets = {k:n for n,(k,i,_) in enumerate(order) if i==0}
    check(len(order)==len(control)==11235 and len(offsets)==3909,"site count")
    _,sigs = dims.pinned(arm/"compiler/execution-formals",abi.REPORT)
    expected = json.loads(sigs["sites.json"])
    _,forms = dims.pinned(arm/"compiler/formals",abi.dec.REPORT)
    bindings = json.loads(forms["bindings.json"])
    _,dimension = dims.pinned(root/"execution-dimensions",dims.REPORT)
    existing = json.loads(dimension["dimensions.json"])
    tree = packet/"inputs/new/arm-v9.4-a"
    files = {k:read(tree/k,12<<20,h).decode() for k,h in abi.source.pin.arm(tree,"new")[0]["inputs"]}
    _,bodies = abi.source_syntax(files)
    fields = abi.dec.read_source({k:files[k] for k in abi.source.INSTRUCTIONS})
    model = read(arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",512<<20,abi.dec.MODEL)
    spans = abi.census.index(model)
    helpers = selector_helpers("\n".join(files.values()),model,spans)
    records,samples = {},{}
    keys = [k for k in sorted(expected) if len(expected[k]["calls"])>1]
    inventory = []
    for start in range(0,len(keys),128):
        group = keys[start:start+128]
        batch = []
        for k in group:
            shape = fields[k]
            ranges = bindings[k]["slices"]
            field_map = dict(zip(map(abi.encode,shape.args),ranges,strict=True))
            batch.append((bodies[k][2],model[spans[k]].decode(),field_map,expected[k]["pruned"]))
        for k,sample,result in zip(group,batch,selector_batch(batch),strict=True):
            body,code,field_map,pruned = sample
            record,trace,left,right = result
            target,actuals,_ = bodies[k]
            site,shape = expected[k],fields[k]
            params,_ = abi.head(code,k)
            source = [[i,s.strip().removesuffix(";")] for i,s in enumerate(body.strip().splitlines())
                      if "assert(" in s]
            emitted = [[i,"sail_assert(false," in s] for i,s in enumerate(paths.prepare(code).splitlines())
                       if "sail_assert(" in s]
            inventory.append([k,site["target"],site["calls"],pruned,target,actuals,
                              abi.dec.shape(shape.args),shape.pattern,list(field_map),shape.slices,
                              bindings[k]["slices"],params,abi.CALL.findall(code),offsets[k],record,
                              source,emitted,left,right,trace])
            records[k] = record
            samples.setdefault(record["mode"],sample)
            if record["gated"]:
                samples.setdefault("gated",sample)
    sites,tagged,positions,arms,assertions,unreachable = selector("inventory",[order,control,inventory])
    check(len(records)==1769 and len(positions)==9095 and set(existing)<=records.keys() and
          sum(len(v["calls"]) for v in expected.values() if len(v["calls"])==1)==2140,
          "multiple call inventory")
    check(len(assertions)==75 and len(unreachable)==58,"selector assertions")
    checks = selector_controls(samples)
    ids,source = write_checker("selectors",tagged).split(b"\n",1)
    for i,(k,(offset,target,n),idx) in enumerate(zip(keys,sites,json.loads(ids),strict=True)):
        records[k].update(offset=offset,target=target,count=n,program=idx,inventory_index=i)
    lean = {k:bound[k+".lean"].decode() for k in STAGES["lengths"]["parents"]}
    lean["InnerLengths"] = (HERE/"InnerLengths.lean").read_text()
    lean["InnerLengthRows"] = source.decode()
    stats = dict(model=abi.dec.MODEL,signatures=abi.REPORT,formals=abi.dec.REPORT,
                 dimensions=dims.REPORT,sites=SITE_REPORT,decoders=len(records),
                 calls=len(positions),sizes=Counter(len(r["c_calls"]) for r in records.values()),
                 modes=Counter(r["mode"] for r in records.values()),helpers=helpers,controls=checks,
                 fallback=Counter(ty for r in records.values() for k,i,ty,*_ in r["fallbacks"]),
                 programs=len({r["program"] for r in records.values()}),prior_dimensions=len(existing))
    for key in ("source_assertions","transfers","skipped","source_calls","c_calls"):
        stats[key] = sum(len(r[key]) for r in records.values())
    return stats,dict(paths=records,positions=positions,arms=arms,assertions=assertions,
                      unreachable=unreachable),lean


def operand_bundle(stats,products,files,logs):
    import dispatch_audit
    from execution_dimensions import abi
    data = {k+".json":serialized(body) for k,body in products.items()}
    data.update({k+".lean":v.encode() for k,v in files.items()})
    stats.update(logs=logs,audited=dispatch_audit.verified(files,logs),
                 files={k:digest(v) for k,v in data.items()})
    data["report.json"] = abi.serialize(stats,pretty=True)
    return data


def operand_delivery(args,pin,stats,products,files,label):
    import dispatch_audit
    if args.archive:
        logs = json.loads(read(args.archive/"report.json",1<<20,pin))["logs"]
    else:
        check(args.lean_bin,"supply --lean-bin for fresh proof replay")
        with TemporaryDirectory() as stage:
            logs = dispatch_audit.replay(files,Path(stage)/"proof",args.lean_bin.resolve(),1)
    publish(args,pin,operand_bundle(stats,products,files,logs))
    print(label,pin)


def length_proofs(args):
    stats,products,files = length_projection(args.packet,args.arm,args.root,args.operands)
    operand_delivery(args,LENGTH_REPORT,stats,products,files,
                     "Verified selectors for 9,095 static calls in 1,769 decoders.")


def decoder_join(packet,arm,root,operands,lengths):
    """Rebuild both input projections and require identical qualified payloads."""
    from collections import Counter
    from types import SimpleNamespace
    import execution_dimensions as dims
    from execution_dimensions import abi
    s,sd = dims.pinned(operands/"sites",SITE_REPORT)
    l,ld = dims.pinned(lengths,LENGTH_REPORT)
    check(s["model"]==l["model"]==abi.dec.MODEL and l["sites"]==SITE_REPORT and
          s["signatures"]==l["signatures"]==abi.REPORT,"incompatible parents")
    _,sig = dims.pinned(arm/"compiler/execution-formals",abi.REPORT)
    raw = abi.documents(packet,arm/"compiler/fixed/arm-v9.4-a/c/armv9.c")
    check(raw.pop("report.json")==abi.source.pin.read(arm/"compiler/execution-formals/report.json",
                                                    1<<20,abi.REPORT) and raw==sig,"site projection")
    expected = json.loads(raw["sites.json"])
    sources = SimpleNamespace(arm=arm,**{k:operands/k for k in SITE_PARENTS})
    parent,products,_ = ordered_sites(sources)
    check({k+".lean":body.encode() for k,body in parent.items()} |
          {k+".json":serialized(v) for k,v in products.items()} == sd,"operand projection")
    stats,extra,files = length_projection(packet,arm,root,operands)
    recomputed = operand_bundle(stats,extra,files,l["logs"])
    check(recomputed.pop("report.json")==abi.source.pin.read(lengths/"report.json",1<<20,LENGTH_REPORT)
          and recomputed==ld,"length projection")
    check(all(files[k]==parent[k] for k in files.keys()&parent.keys()),"unequal imported proofs")
    shapes = expected,products["labels"],products["sites"],extra["paths"],extra["arms"],extra["positions"]
    payload = run_checker("reconciliation/decoder_join",[],[
        serialized(shapes),(HERE/"decoder_join/InnerJoinRows.lean.in").read_bytes()])
    header,lean = payload.split(b"\n",1)
    headers,controls,gated_decoders,gated_calls,source,emitted = json.loads(header)
    files.update(parent)
    files["InnerJoin"] = (HERE/"InnerJoin.lean").read_text()
    files["InnerJoinIndex"] = (HERE/"InnerJoinIndex.lean").read_text()
    files["InnerJoinRows"] = lean.decode()
    info = dict(model=abi.dec.MODEL,parents=dict(sites=SITE_REPORT,lengths=LENGTH_REPORT),
                signatures=abi.REPORT,controls=controls,calls=len(products["labels"]),
                decoders=len(headers),sites_by_size=Counter(h[3] for h in headers),
                gated_decoders=gated_decoders,gated_calls=gated_calls,
                source_slots=source,c_slots=emitted)
    return files,dict(headers=headers,labels=products["labels"],sites=products["sites"]),info


def lookup_source(headers, targets):
    def token(value):
        check(isinstance(value,str) and value and not any(c.isspace() for c in value),"target name")
        return value
    names = "".join(token(name)+"\n" for name in targets)
    rows = "".join(f"{token(name)} {calls}\n" for _,name,_,calls,_,_ in headers)
    return run_checker("reconciliation/operand_audit", ["lookup"],
                       [names.encode(),rows.encode(),(AUDIT/"EffectLookupRows.lean.in").read_bytes()]).decode()


def combine(stage, inherited, local):
    def manifest(entries):
        for name,source in entries:
            check(name and not any(c.isspace() for c in name),"invalid module name")
            yield name+" "+digest(source.encode())+"\n"
    request = "".join(manifest(inherited))+"\n"+"".join(manifest(local))
    selected = native("combine",stage,request)
    return {name:source for (name,source),keep in zip(inherited+local,selected,strict=True)
            if keep == ord("1")}


def return_rows(graph,steps):
    template = (HERE/"decoder_exits/ReturnRows.lean.in").read_bytes()
    data = run_checker("reconciliation/decoder_exits",["render"],[serialized([graph,steps]),template])
    count,source = data.split(b"\n",1)
    return source.decode(),int(count)


def decoder_returns(args,plan):
    import execution_writes_paths as paths
    locations = {}
    rs,_,_,model,spans = paths.decoder_corpus(args,target=False,locations=locations)
    inputs = [[k,*locations[k],d.body.splitlines(),d.observed,d.code,paths.expand(d.code).splitlines()]
              for k,d in rs.items()]
    functions = [[name,s.start,s.stop] for name,s in spans.items()]
    settings = (HERE/"inner_events/events.json").read_bytes()
    output = run_checker("reconciliation/decoder_exits",["audit"],
                         [serialized([inputs,functions]),settings,model])
    throws,steps,graph,report = json.loads(output)
    tables = dict(throws=dict(zip(rs,throws,strict=True)),
                  paths=dict(zip(rs,steps,strict=True)),graph=graph)
    source,report["distinct"] = return_rows(graph,[s for group in steps for s in group])
    files = {k:(HERE/(k+".lean")).read_text() for k in plan["local"]}
    files["ReturnRows"] = source
    print(report["counts"],report["helpers"],report["distinct"],flush=True)
    seal(args,plan["report"],files,tables,report,plan["imports"],plan["negative"])


def exit_index(report,returns,join):
    graph = json.loads(returns["graph.json"])
    paths = json.loads(returns["paths.json"])
    labels = join["labels.json"]
    check((report["support"],report["calls"],report["unchecked"])==(872,11235,398),"return graph")
    source = run_checker("reconciliation/exit_index",[],
        [serialized(sorted(graph)),serialized(list(paths.items())),labels,
         (HERE/"exit_index/ExitIndex.lean.in").read_bytes()])
    # Reconstruct the independent parent module in the same caller order.
    steps = [paths[k][i] for k,i,_ in json.loads(labels)]
    original,count = return_rows(graph,steps)
    check(original.encode()==returns["ReturnRows.lean"] and count==261,"summary order")
    return source.decode()


def count_table(mode,parts,template):
    # The two keyed parents must be in exactly the header order.
    # Preserve the authenticated member order when passing them to Makoto.
    packet = b"["+b",".join(parts)+b"]"
    return run_checker("reconciliation/count_chain",[mode],
                       [packet,(HERE/"count_chain"/template).read_bytes()]).decode()


def sources(stage, args):
    import execution_dimensions as dims
    plan = STAGES[stage]
    parents,reports = {},{}
    inherited = []
    for key,pin in plan["parents"].items():
        folder = getattr(args,key,None)
        if folder is None:
            folder = args.inner/key
        reports[key],data = dims.pinned(folder,pin)
        parents[key] = data
        if stage != "lookup" or key == "execution":
            inherited.extend((k[:-5],v.decode()) for k,v in data.items() if k.endswith(".lean"))
    local = []
    if stage == "completion":
        local.append(("ExitIndex",exit_index(reports["returns"],parents["returns"],parents["join"])))
    local.extend((name,(HERE/(name+".lean")).read_text()) for name in plan["local"])
    if stage == "chain":
        parts = [parents["join"]["headers.json"],parents["effects"]["calls.json"],
                 parents["paths"]["events.json"],parents["returns"]["paths.json"]]
        local.append(("ChainRows",count_table("chain",parts,"ChainRows.lean.in")))
    if stage == "lookup":
        local.append(("EffectLookupRows",lookup_source(json.loads(parents["join"]["headers.json"]),
                                                      json.loads(parents["values"]["targets.json"]))))
    return combine(stage,inherited,local)


def selected(args,plan):
    import terminal_boot
    import execution_dimensions as dims
    from execution_dimensions import abi
    files = {}
    for name,pin in plan["parents"].items():
        _,data = dims.pinned(getattr(args,name),pin)
        for path,raw in data.items():
            if path.endswith(".lean"):
                check(files.setdefault(path[:-5],raw.decode())==raw.decode(),"module drift")
    for name,pin in plan["enable"].items():
        files[name] = read(args.enable/(name+".lean"),4<<20,pin).decode()
    source = (HERE/"InnerSelected.lean").read_text()
    files["InnerSelected"] = source
    tree = args.packet/"inputs/new/arm-v9.4-a"
    text = "\n".join(read(tree/k,12<<20,h).decode() for k,h in abi.source.pin.arm(tree,"new")[0]["inputs"])
    names,_,_ = terminal_boot.feature_source(text)
    features = json.loads(native("features",source,json.dumps(names)))
    summary = dict(**plan["parents"],enable=plan["enable"],features=features,groups=64,sites=176)
    seal(args,plan["report"],files,{},summary,plan["imports"],plan["negative"])


def locations(source):
    return json.loads(run_checker("reconciliation/operand_audit",["selectors"],[source.encode()]))


def supplement(args,plan):
    import execution_dimensions as dims
    (name,pin), = plan["parents"].items()
    info,data = dims.pinned(getattr(args,name),pin)
    files = {k[:-5]:v.decode() for k,v in data.items() if k.endswith(".lean")}
    check(len(files)==plan["modules"] and validate(files,info["logs"])==plan["audited"],name+" archive")
    if args.stage=="extension":
        inputs = {k:json.loads(data[k+".json"]) for k in ("rows","calls")}
        calls = json.loads(run_checker("reconciliation/operand_audit",["extension"],[serialized(inputs)]))
    else:
        source = files["RemainingEffectRows"]
        calls = locations(source)
        for before,after in (("target4,696","target4,697"),("target20,4018","target20,4017"),
                             ("chunk0 :","chunk1 :")):
            check(before in source,"missing control")
            try:
                locations(source.replace(before,after,1))
            except ValueError as exc:
                check("invalid operand proof" in str(exc),"unexpected selector failure")
                continue
            raise ValueError("accepted changed location "+before)
    for module in plan["local"]:
        files[module] = (HERE/(module+".lean")).read_text()
    summary = dict(parent=pin,calls=len(calls),**plan["summary"])
    seal(args,plan["report"],files,{"calls":calls},summary,plan["imports"],plan["negative"],
         jobs=args.jobs or 2,label=plan["label"])


BINDINGS = HERE/"binding_tables"


def argument_proofs(args,plan):
    import execution_dimensions as dims
    parent = STAGES["selectors"]["report"]
    info,data = dims.pinned(args.selectors,parent)
    files = {k[:-5]:v.decode() for k,v in data.items() if k.endswith(".lean")}
    check(len(files)==104 and validate(files,info["logs"])==759,"selectors archive")
    raw = read(args.ranges/"formals.json",1<<20,plan["formals"])
    for i in range(4):
        changed = json.loads(raw)
        changed[0][i] = changed[0][i]+1 if i<3 else "datasize"
        check(digest(serialized(changed))!=plan["formals"],"accepted changed argument request")
    rows = run_checker("reconciliation/binding_tables",["arguments"],
        [raw,data["OperandCorpus.lean"],data["ScalarCorpus.lean"],
         (BINDINGS/"witnesses.json").read_bytes(),(BINDINGS/"ArgumentRows.lean.in").read_bytes()])
    for name in plan["local"]:
        files[name] = rows.decode() if name=="ArgumentRows" else (HERE/(name+".lean")).read_text()
    summary = dict(parent=parent,inputs=plan["formals"],locations_checked=4,calls=662,programs=216,
                   formulas=38,positions=len(json.loads(raw)))
    seal(args,plan["report"],files,{},summary,plan["imports"],plan["negative"],{"formals.json":raw},
         jobs=args.jobs or 2,label=plan["label"])


def policy_proofs(args,plan):
    import integrated_policy as policy
    import execution_dimensions as dims
    from execution_dimensions import abi
    parent = STAGES["lookup"]["report"]
    _,data = dims.pinned(args.effects/"lookup",parent)
    files = {k[:-5]:v.decode() for k,v in data.items() if k.endswith(".lean")}
    check(len(files)==89,"lookup modules")
    model,_,_,rules = policy.inputs(args.packet,args.arm)
    _,code = policy.source(args.packet)
    values = abi.compare_enum("Constraint",code,model.decode())
    choices = serialized(dict(values=values,rules=rules,fallback=policy.FALLBACK))
    output = run_checker("reconciliation/binding_tables",["policy"],
        [choices,data["ObservationRows.lean"],data["ExecutionRepliesRows.lean"],
         (BINDINGS/"choice.json").read_bytes()])
    rows,size,body = output.split(b"\n",2)
    files.update(ObservationRows=body[:int(size)].decode(),ExecutionRepliesRows=body[int(size):].decode())
    for name in plan["local"]:
        files[name] = (HERE/(name+".lean")).read_text()
    summary = dict(parent=parent,policy=policy.REPORT,decoders=3909,calls=11235,targets=2573,modules=len(files))
    seal(args,plan["report"],files,dict(replies=json.loads(rows)),summary,plan["imports"],plan["negative"])


def options(doc,names):
    p = argparse.ArgumentParser(description=doc)
    for k in names:
        p.add_argument("--"+k,type=Path,required=True)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out",type=Path)
    mode.add_argument("--archive",type=Path)
    p.add_argument("--lean-bin",type=Path)
    p.add_argument("--jobs",type=int,choices=range(1,5),default=3)
    return p.parse_args()


def invocation(args,plan):
    import inner_replies
    import execution_dimensions as dims
    files,parents = {},{}
    for key,pin in plan["parents"].items():
        _,data = dims.pinned(getattr(args,key),pin)
        parents[key] = data
        for k,v in data.items():
            if k.endswith(".lean"):
                check(files.setdefault(k[:-5],v.decode())==v.decode(),"conflicting "+k)
    dims.pinned(args.operands/"sites",SITE_REPORT)
    for name in plan["local"]:
        check(name not in files,"duplicate entry import")
        files[name] = (HERE/(name+".lean")).read_text()
    check("InnerCoverageRows" not in files,"duplicate proof source")
    files["InnerCoverageRows"] = inner_replies.coverage(args.operands,parents["join"],parents["replies"])
    return files


def expansion_sources(args,events):
    import execution_helpers as helpers
    import execution_dimensions as dims
    from execution_dimensions import abi
    tree = args.packet/"inputs/new/arm-v9.4-a"
    data = {k:read(tree/k,12<<20,h).decode() for k,h in abi.source.pin.arm(tree,"new")[0]["inputs"]}
    files = {k:data[k] for k in abi.source.INSTRUCTIONS}
    _,callers = abi.source_syntax(files)
    selectors = abi.dec.read_source(files)
    _,dispatch = dims.pinned(args.arm/"compiler/formals",abi.dec.REPORT)
    bound = json.loads(dispatch["bindings.json"])
    model = read(args.arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",512<<20,abi.dec.MODEL)
    spans = abi.census.index(model)
    _,c,_ = helpers.read_helpers("\n".join(data.values()),model,spans)
    check('sail_assert(zcbz3461, "src/v8_base.sail:4032.22-4032.23")' in c["UsingAArch32"],
          "wrong assertion")
    records = {}
    for k in events:
        body = callers[k][2]
        emitted = model[spans[k]]
        if "AdvSIMDExpandImm(" not in body:
            check(b"zAdvSIMDExpandImm(" not in emitted,"unmatched generated expansion")
            continue
        spec = selectors[k]
        fields = dict(zip(spec.args,spec.slices,strict=True))
        check(bound[k]["slices"]==list(map(list,spec.slices)) and
              abi.head(emitted.decode(),k)[0]==", ".join("uint64_t "+abi.encode(n) for n in fields),
              "invalid header")
        records[k] = body,emitted.decode(),fields
    return records


def decoder_flow(args,plan):
    import execution_dimensions as dims
    import execution_writes_paths as paths
    import inner_paths
    rs,_,_,_,_ = paths.decoder_corpus(args,source=False)
    _,data = dims.pinned(args.paths,inner_paths.REPORT)
    order = json.loads(data["events.json"])
    inputs = []
    for (key,decoder),(label,event) in zip(rs.items(),order.items(),strict=True):
        flow = paths.Flow(decoder.target,{})
        events = paths.observed_c(flow,decoder.generated)
        inputs.append([key,flow.lines,events,label,event,decoder.code])
    output = run_checker("reconciliation/decoder_flow",["audit"],[serialized(inputs)])
    rows,totals,controls = json.loads(output)
    results = dict(zip(rs,rows,strict=True))
    files = {k:(HERE/(k+".lean")).read_text() for k in plan["local"]}
    report = dict(paths=inner_paths.REPORT,totals=Counter(totals),controls=controls)
    print(report["totals"],flush=True)
    seal(args,plan["report"],files,dict(flow=results),report,plan["imports"],plan["negative"])


def request_module(calls):
    terms = [arg for row in calls for arg in row[-1]]
    keys,defs = write_checker("terms",terms).split(b"\n",1)
    raw = run_checker("reconciliation/request_sites",["render"],[
        serialized([calls,json.loads(keys)]),defs,(HERE/"request_sites/RequestRows.lean.in").read_bytes()])
    summary,lean = raw.split(b"\n",1)
    return json.loads(summary),lean.decode()


def request_proofs(args,plan):
    import execution_dimensions as dims
    import inner_observe
    import inner_paths
    from inner_paths import paths,ep,pred
    _,raw = dims.pinned(args.paths,inner_paths.REPORT)
    _,obs = dims.pinned(args.observe,inner_observe.REPORT)
    events = json.loads(raw["events.json"])
    rs,tags,_,_ = inner_paths.inputs(args)
    inputs,contexts = [],{}
    for k,decoder in rs.items():
        rows = events[k][2]
        aligned = []
        if any(action[0]=="helper" for _,_,_,action in rows):
            fields = decoder.fields
            s = ep.Sail(decoder.source)
            s.paths = paths.source_paths(s.text)
            q = pred.Flow(decoder.target,{n:v[1] for n,v in fields.items()}|s.widths)
            pred.configure(s,q)
            contexts[k] = pred.Context(s,q,fields,tags)
            aligned = [[[ty,v,n],[z,y,m]] for ((ty,v),_,n),((z,y),_,m)
                       in inner_paths.align_events(k,decoder,q)]
        inputs.append([k,rows,aligned])
    selected = run_checker("reconciliation/request_sites",["select"],[serialized(inputs)])
    calls = []
    for k,name,i,xs,ys,parsed,n,m in json.loads(selected):
        ctx = contexts[k]
        terms = []
        for source,target in zip(parsed,ys,strict=True):
            t = ep.parse_sail(source)
            ep.match(ctx.sail,t,ctx.c.pred(target,m),())
            terms.append(ctx.value(paths.source_expr(t),n,m))
        calls.append([k,name,i,xs,ys,terms])
    summary,lean = request_module(calls)
    summary["counts"] = Counter(summary["counts"])
    files = {k[:-5]:v.decode() for k,v in obs.items() if k.endswith(".lean")}
    files.update({k:(HERE/(k+".lean")).read_text() for k in plan["local"]})
    files["RequestRows"] = lean
    report = dict(paths=inner_paths.REPORT,observe=inner_observe.REPORT,**summary,
                  oracles=contracts([[t for row in calls for t in row[-1]]])[0])
    print(report,flush=True)
    seal(args,plan["report"],files,dict(requests=calls),report,plan["imports"],plan["negative"])


def expansion_proofs(args,plan):
    import execution_helpers as helpers
    import inner_paths
    import execution_dimensions as dims
    from execution_dimensions import abi
    check(bool(args.out)==bool(args.lean_bin),"use --lean-bin with --out")
    files,parts = {},[]
    deps = ((args.guarded,STAGES["guarded"]["report"]),(args.requests,STAGES["requests"]["report"]),
            (args.paths,inner_paths.REPORT),(args.operands/"helpers",helpers.REPORT))
    for src,pin in deps:
        _,part = dims.pinned(src,pin)
        parts.append(part)
        for k,v in part.items():
            if k.endswith(".lean"):
                check(files.setdefault(k[:-5],v.decode())==v.decode(),"different "+k)
    guards,request,paths,helper = parts
    _,prior = dims.pinned(args.root/"execution-operands",base.REPORT)
    check(prior["ExecutionOperands.lean"]==helper["ExecutionOperands.lean"],"other operands")
    calls = json.loads(request["requests.json"])
    check(request["RequestRows.lean"].decode()==request_module(calls)[1],"wrong requests module")
    events = json.loads(paths["events.json"])
    payload = dict(guards=json.loads(guards["guards.json"]),requests=calls,events=events,
                   positions=json.loads(helper["positions.json"]),rules=json.loads(helper["rules.json"]),
                   records=expansion_sources(args,events))
    result = run_checker("reconciliation/expand_requests",[],[
        serialized(payload),(HERE/"expand_requests/ExpandRows.lean.in").read_bytes()])
    header,lean = result.split(b"\n",1)
    rows,shapes,edits = json.loads(header)
    files["InnerExpand"] = (HERE/"InnerExpand.lean").read_text()
    files["ExpandRows"] = lean.decode()
    if args.archive:
        logs = json.loads(read(args.archive/"report.json",1<<20,plan["report"]))["logs"]
    else:
        with TemporaryDirectory() as tmp:
            logs = base.dispatch_audit.replay(files,Path(tmp)/"proof",args.lean_bin.resolve(),3)
    audited = validate(files,logs)
    check(audited==394,"different declaration inventory")
    data = {k+".lean":v.encode() for k,v in files.items()}
    data.update({"expansions.json":serialized(rows),"shapes.json":serialized(shapes)})
    report = dict(model=abi.dec.MODEL,helpers=helpers.REPORT,paths=inner_paths.REPORT,
                  requests=STAGES["requests"]["report"],guarded=STAGES["guarded"]["report"],operands=base.REPORT,
                  controls=edits,calls=len(rows),shapes=len(shapes),a32=22,a64=5,
                  audited=audited,logs=logs,files={k:digest(v) for k,v in data.items()})
    data["report.json"] = serialized(report)
    publish(args,plan["report"],data)
    print("Checked 27 expansion requests, 81 edits and 394 proof dependencies.",plan["report"])


REPLY_PROGRAMS = json.loads((HERE/"reply_tables/programs.json").read_bytes())


def helper_reply(mode,value):
    return json.loads(run_checker("reconciliation/reply_tables",[mode],[serialized(value)]))


def reply_program(raw,compiled,mask):
    """Feed the shared helper grammar to the native interpreters."""
    from execution_helpers_paths import parse
    config = REPLY_PROGRAMS
    if mask:
        names = config["masks"] if compiled else config["masks"][:1]
    else:
        names = config["both"]+(config["extra"] if compiled else [])
    bodies = helper_reply("prepare",[[name,raw[name],compiled] for name in names])
    programs = []
    for name,text in zip(names,bodies,strict=True):
        parsed = parse(text,name,compiled)
        programs.append([name,parsed.params,parsed.code,parsed.out])
    return programs


def paired_masks(sail,c):
    return helper_reply("masks",[reply_program(sail,False,True),reply_program(c,True,True)])


def reply_banks(sail,c,enums):
    return helper_reply("banks",[reply_program(sail,False,False),reply_program(c,True,False),enums])


def reply_controls(sail,c):
    rules = REPLY_PROGRAMS["controls"]
    changes = helper_reply("mutations",[sail,c,rules])
    controls = []
    for n,((label,side,key,*_),changed) in enumerate(zip(rules,changes,strict=True)):
        raw = (sail,c)[side]
        compiled,mask = bool(side),key=="DecodeBitMasks"
        helper_reply("probe",[n,reply_program(raw,compiled,mask)])
        try:
            mutant = reply_program({**raw,key:changed},compiled,mask)
            helper_reply("probe",[n,mutant])
        except ValueError:
            controls.append(label)
        else:
            raise ValueError("accepted "+label)
    return controls


def reply_inputs(packet,arm):
    from execution_dimensions import abi
    tree = packet/"inputs/new/arm-v9.4-a"
    files = {k:read(tree/k,12<<20,h) for k,h in abi.source.pin.arm(tree,"new")[0]["inputs"]}
    model = read(arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",512<<20,abi.dec.MODEL)
    config = REPLY_PROGRAMS
    primitives = json.loads((HERE/"reply_rows/primitives.json").read_bytes())
    names = config["both"]+["DecodeBitMasks"]
    source,enums = json.loads(run_checker("reconciliation/reply_rows",["sources"],[
        serialized([names,primitives]),files["src/v8_base.sail"],files["src/stubs.sail"],
        b"\n".join(files.values()),model]))
    spans = abi.census.index(model)
    keys = sorted(set(source) | set(config["extra"]) | set(config["masks"]) | {"HighestSetBit"})
    c = {k:model[spans["z"+k]].decode() for k in keys}
    abi.census.correspond(scalar_scan(True).encode(),c["HighestSetBit"].encode())
    return source,c,enums


def reply_projection(packet,arm,folder):
    import execution_writes as writes
    from execution_dimensions import abi, pinned
    parent,data = pinned(folder,writes.REPORT)
    check(parent["model"]==abi.dec.MODEL and parent["runtime"]==writes.runtime(packet),
          "wrong runtime or repaired C")
    traces,bindings = (json.loads(data[k+".json"]) for k in ("traces","bindings"))
    requests = REPLY_PROGRAMS["requests"]
    records = json.loads(run_checker("reconciliation/reply_rows",["sites"],[
        serialized([traces,bindings,contracts(traces),requests])]))
    source,c,enums = reply_inputs(packet,arm)
    tables = reply_banks(source,c,enums)
    masks = paired_masks(source,c)
    check(masks["cases"]==dict(pair=23360,undefined=1216,assertion=8192),"mask outcomes changed")
    stats = dict(writes=writes.REPORT,model=abi.dec.MODEL,runtime=parent["runtime"],
                 groups=Counter(r[4] for r in records),positions=len(records),
                 calls=len({tuple(r[:2]) for r in records}),decoders=len({r[0] for r in records}),
                 controls=reply_controls(source,c),masks=masks,remaining=parent["helper_values"]-len(records),
                 hashes={k+ext:digest(v.encode()) for codes,ext in ((source,".sail"),(c,".c"))
                         for k,v in codes.items()})
    products = dict(positions=[r[:3] for r in records],sites=records,
                    tables=dict(source=tables[0],emitted=tables[1],enums=enums))
    files = {k:data[k+".lean"].decode() for k in ("ExecutionOperands","ExecutionWrites",
                                                  "ExecutionWritesRows")}
    files["ExecutionReplies"] = (HERE/"ExecutionReplies.lean").read_text()
    files["ExecutionRepliesRows"] = run_checker("reconciliation/reply_rows",["render"],[
        serialized([tables,records,len(enums["Constraint"]),requests]),
        (HERE/"reply_rows/ExecutionRepliesRows.lean.in").read_bytes()]).decode()
    return stats,products,files


def reply_proofs(args):
    import execution_dimensions as dims
    stats,products,files = reply_projection(args.packet,args.arm,args.writes)
    available = {tuple(r[:3]) for r in dims.open_positions(args.arm,args.root) if r[6][0]=="writes"}
    check(set(map(tuple,products["positions"]))<=available,"wrong operand parent")
    operand_delivery(args,REPLY_REPORT,stats,products,files,
                     "Verified helper replies at 550 guarded arguments.")


def mask_proofs(args,plan):
    import inner_paths
    import execution_dimensions as dims
    _,req = dims.pinned(args.requests,STAGES["requests"]["report"])
    _,paths = dims.pinned(args.paths,inner_paths.REPORT)
    parent,data = dims.pinned(args.operands/"replies",REPLY_REPORT)
    source,c,_ = reply_inputs(args.packet,args.arm)
    bundle = b"[" + b",".join([req["requests.json"],paths["events.json"],data["sites.json"]]) + b"]"
    folder = HERE/"mask_requests"
    raw = run_checker("reconciliation/mask_requests",[],[
        bundle,c["DecodeBitMasks"].encode(),(folder/"modes.json").read_bytes(),
        (folder/"MaskRows.lean.in").read_bytes()])
    header,lean = raw.split(b"\n",1)
    records,tests,throws,asserts = json.loads(header)
    projected = paired_masks(source,c)
    check(projected == parent["masks"],"paired helper semantics changed")
    files = {}
    for group in (req,paths,{"ExecutionReplies.lean":data["ExecutionReplies.lean"]}):
        for key,body in group.items():
            if key.endswith(".lean"):
                check(files.setdefault(key[:-5],body.decode()) == body.decode(),"changed common module")
    for name in plan["local"]:
        files[name] = (HERE/(name+".lean")).read_text()
    files["MaskRows"] = lean.decode()
    report = dict(requests=STAGES["requests"]["report"],paths=inner_paths.REPORT,replies=REPLY_REPORT,
                  helper=projected,transfers=len(records),consumers=30,
                  throws=throws,assertions=asserts,mutations=tests)
    print(projected,flush=True)
    seal(args,plan["report"],files,dict(decoders=records),report,plan["imports"],plan["negative"])


def binding_proofs(args,plan):
    import effect_graph
    import execution_dimensions as dims
    from execution_dimensions import abi
    _,values = dims.pinned(args.values,effect_graph.VALUE_REPORT)
    _,formals = dims.pinned(args.arm/"compiler/execution-formals",abi.REPORT)
    targets = json.loads(values["targets.json"])
    sigs = json.loads(formals["signatures.json"])
    rows = [[k,sigs[k]["parameters"],code] for k,code in sorted(targets.items())]
    raw = run_checker("reconciliation/effect_programs",["bindings"],
                      [serialized(rows),(HERE/"effect_programs/Bindings.lean.in").read_bytes()])
    header,source = raw.decode().split("\n",1)
    patterns,names,total,swaps = json.loads(header)
    report = dict(values=effect_graph.VALUE_REPORT,signatures=abi.REPORT,targets=len(names),uses=total,
                  swaps=swaps,patterns=len(patterns))
    print(report,flush=True)
    seal(args,plan["report"],dict(EffectBindings=source),dict(patterns=patterns,targets=names),
         report,plan["imports"],plan["negative"])


def main():
    p = argparse.ArgumentParser(description=__doc__,allow_abbrev=False)
    stage = p.add_mutually_exclusive_group(required=True)
    stage.add_argument("--interaction",dest="stage",action="store_const",const="interaction")
    for key in STAGES:
        stage.add_argument("--run-"+key,dest="stage",action="store_const",const=key)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--out",type=Path)
    mode.add_argument("--archive",type=Path)
    p.add_argument("--lean-bin",type=Path)
    fields = sorted({k for plan in STAGES.values() for k in plan["inputs"]})
    for field in fields:
        p.add_argument("--"+field,type=Path)
    for field in ("object","gmp","clang"):
        p.add_argument("--"+field,type=Path)
    p.add_argument("--jobs",type=int,choices=range(1,5))
    args = p.parse_args()
    plan = (json.loads((AUDIT/"interaction.json").read_bytes()) if args.stage == "interaction"
            else STAGES[args.stage])
    if {k for k in fields if getattr(args,k) is not None} != set(plan.get("inputs",())):
        p.error("expected paths for "+args.stage+" "+", ".join(plan.get("inputs",())))
    if not plan.get("label") and args.jobs is not None and args.stage != "bindings":
        p.error("this stage runs serially")
    if args.stage != "trials" and any((args.object,args.gmp,args.clang)):
        p.error("object, GMP and compiler paths apply only to trial replay")
    if args.stage == "trials":
        if args.out and not (args.object and args.gmp):
            p.error("fresh trials require --object and --gmp")
        scalar_trials(args,plan)
    elif args.stage == "interaction":
        files = {name:(HERE/(name+".lean")).read_text() for name in plan["files"]}
        seal(args,plan["report"],files,{},{"interface":plan["interface"]},plan["imports"],plan["negative"])
    elif args.stage in ("plain","guarded","builtin"):
        import inner_replies
        inner_replies.availability(args,plan)
    elif args.stage == "lengths":
        length_proofs(args)
    elif args.stage == "returns":
        decoder_returns(args,plan)
    elif args.stage == "flow":
        decoder_flow(args,plan)
    elif args.stage == "requests":
        request_proofs(args,plan)
    elif args.stage == "expand":
        expansion_proofs(args,plan)
    elif args.stage == "masks":
        mask_proofs(args,plan)
    elif args.stage == "join":
        files,tables,summary = decoder_join(args.packet,args.arm,args.root,args.operands,args.lengths)
        seal(args,JOIN_REPORT,files,tables,summary,plan["imports"],plan["negative"])
        print("Joined 3,909 decoders to 11,235 execution sites.")
    elif args.stage == "scalar":
        scalar_proofs(args,plan)
    elif args.stage == "replies":
        reply_proofs(args)
    elif args.stage == "arithmetic":
        arithmetic_proofs(args,plan)
    elif args.stage == "closure":
        closure_proofs(args,plan)
    elif args.stage == "entry":
        entry_proofs(args,plan)
    elif args.stage == "sites":
        files,tables,summary = ordered_sites(args)
        seal(args,SITE_REPORT,files,tables,summary,plan["imports"],plan["negative"])
        print("Checked 11,235 ordered call sites, 1,078 outer conditions and 24 IT read positions.")
    elif args.stage == "bindings":
        binding_proofs(args,plan)
    elif args.stage == "arguments":
        argument_proofs(args,plan)
    elif args.stage == "policy":
        policy_proofs(args,plan)
    elif args.stage == "selected":
        selected(args,plan)
    elif args.stage in ("extension","selectors"):
        supplement(args,plan)
    elif args.stage == "chain":
        summary = dict(parents=plan["parents"],decoders=3909,targets=64,calls=176,
                       mutations=["gate","ordinal","length","feature","pending"])
        seal(args,plan["report"],sources(args.stage,args),{},summary,plan["imports"],plan["negative"])
    elif args.stage == "realized":
        summary = dict(parents=plan["parents"],decoders=3909,helpers=88,arguments=196)
        seal(args,plan["report"],sources(args.stage,args),{},summary,plan["imports"],plan["negative"])
    else:
        files = invocation(args,plan) if args.stage=="invocation" else sources(args.stage,args)
        summary = dict(parents=plan["parents"],sites=SITE_REPORT,decoders=3909,
                       calls=11235,positions=74449)
        seal(args,plan["report"],files,{},summary,plan["imports"],plan["negative"],
             jobs=args.jobs or 3,label=plan["label"])


if __name__ == "__main__":
    main()
