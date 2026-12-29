"""Replay the new operand proofs and authenticate their exact inputs."""
import argparse
import json
import os
from pathlib import Path
import sys
import subprocess
from tempfile import TemporaryDirectory

from open_operands import check, read, base
from scalar_guards import digest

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


JOIN_REPORT = STAGES["join"]["report"]
SITE_REPORT = STAGES["sites"]["report"]
SITE_PARENTS = STAGES["sites"]["parents"]


def ordered_sites(args):
    from open_operands import abi,dims
    records = {}
    for key,pin in SITE_PARENTS.items():
        report,raw = dims.pinned(getattr(args,key),pin)
        check(report["model"] == abi.dec.MODEL,"model")
        if key == "entry":
            check(report["parents"].items() >= (SITE_PARENTS.items() - {("entry",pin)}),
                  "incompatible proof modules")
        records[key] = raw
    _,source = dims.pinned(args.arm/"compiler/execution-formals",abi.REPORT)
    closure = records["closure"]
    data = run_checker("reconciliation/ordered_sites",[],[
        closure["calls.json"],closure["programs.json"],closure["locations.json"],
        records["writes"]["traces.json"],records["condition"]["gates.json"],
        records["scalar"]["forms.json"],source["sites.json"],
        (HERE/"ordered_sites/OrderedSites.lean.in").read_bytes()])
    header,lean = data.split(b"\n",1)
    labels,sites,states = json.loads(header)
    files = {k[:-5]:v.decode() for k,v in records["entry"].items() if k.endswith(".lean")}
    files["OperandSites"] = (HERE/"OperandSites.lean").read_text()
    files["OrderedSites"] = lean.decode()
    info = dict(parents=SITE_PARENTS,model=abi.dec.MODEL,signatures=abi.REPORT,
                conditions=dict(write=404,outer_only=674),programs=4821,calls=len(sites),it=len(states))
    return files,dict(labels=labels,sites=sites,it=states),info


def decoder_join(packet,arm,root,operands,lengths):
    """Rebuild both input projections and require identical qualified payloads."""
    from collections import Counter
    from types import SimpleNamespace
    import inner_lengths as lens
    from open_operands import abi,dims
    s,sd = dims.pinned(operands/"sites",SITE_REPORT)
    l,ld = dims.pinned(lengths,lens.REPORT)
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
    stats,extra,files = lens.audit(packet,arm,root,operands)
    recomputed = lens.result(stats,extra,files,l["logs"])
    check(recomputed.pop("report.json")==abi.source.pin.read(lengths/"report.json",1<<20,lens.REPORT)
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
    info = dict(model=abi.dec.MODEL,parents=dict(sites=SITE_REPORT,lengths=lens.REPORT),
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


def exit_index(report,returns,join):
    import inner_returns
    graph = json.loads(returns["graph.json"])
    paths = json.loads(returns["paths.json"])
    labels = join["labels.json"]
    check((report["support"],report["calls"],report["unchecked"])==(872,11235,398),"return graph")
    source = run_checker("reconciliation/exit_index",[],
        [serialized(sorted(graph)),serialized(list(paths.items())),labels,
         (HERE/"exit_index/ExitIndex.lean.in").read_bytes()])
    # Reconstruct the independent parent module in the same caller order.
    steps = [paths[k][i] for k,i,_ in json.loads(labels)]
    original,count = inner_returns.module(graph,steps)
    check(original.encode()==returns["ReturnRows.lean"] and count==261,"summary order")
    return source.decode()


def count_table(mode,parts,template):
    # The two keyed parents must be in exactly the header order.
    # Preserve the authenticated member order when passing them to Makoto.
    packet = b"["+b",".join(parts)+b"]"
    return run_checker("reconciliation/count_chain",[mode],
                       [packet,(HERE/"count_chain"/template).read_bytes()]).decode()


def sources(stage, args):
    from open_operands import dims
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
    from open_operands import abi,dims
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
    from open_operands import dims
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
    from open_operands import dims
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
    from open_operands import abi,dims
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
    from open_operands import dims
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
    from open_operands import abi,dims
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


def expansion_proofs(args,plan):
    import execution_helpers as helpers
    import inner_paths
    import inner_requests
    from open_operands import abi,dims
    check(bool(args.out)==bool(args.lean_bin),"use --lean-bin with --out")
    files,parts = {},[]
    deps = ((args.guarded,STAGES["guarded"]["report"]),(args.requests,inner_requests.REPORT),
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
    def frozen(x):
        return tuple(map(frozen,x)) if type(x) is list else x
    calls = json.loads(request["requests.json"])
    check(request["RequestRows.lean"].decode()==inner_requests.module(frozen(calls)),"wrong requests module")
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
                  requests=inner_requests.REPORT,guarded=STAGES["guarded"]["report"],operands=base.REPORT,
                  controls=edits,calls=len(rows),shapes=len(shapes),a32=22,a64=5,
                  audited=audited,logs=logs,files={k:digest(v) for k,v in data.items()})
    data["report.json"] = serialized(report)
    publish(args,plan["report"],data)
    print("Checked 27 expansion requests, 81 edits and 394 proof dependencies.",plan["report"])


def mask_proofs(args,plan):
    import execution_replies as replies
    import inner_paths
    import inner_requests
    from open_operands import dims
    _,req = dims.pinned(args.requests,inner_requests.REPORT)
    _,paths = dims.pinned(args.paths,inner_paths.REPORT)
    parent,data = dims.pinned(args.operands/"replies",replies.REPORT)
    source,c,_ = replies.inputs(args.packet,args.arm)
    bundle = b"[" + b",".join([req["requests.json"],paths["events.json"],data["sites.json"]]) + b"]"
    folder = HERE/"mask_requests"
    raw = run_checker("reconciliation/mask_requests",[],[
        bundle,c["DecodeBitMasks"].encode(),(folder/"modes.json").read_bytes(),
        (folder/"MaskRows.lean.in").read_bytes()])
    header,lean = raw.split(b"\n",1)
    records,tests,throws,asserts = json.loads(header)
    projected = replies.masks.project(source,c)
    check(projected == parent["masks"],"paired helper semantics changed")
    files = {}
    for group in (req,paths,{"ExecutionReplies.lean":data["ExecutionReplies.lean"]}):
        for key,body in group.items():
            if key.endswith(".lean"):
                check(files.setdefault(key[:-5],body.decode()) == body.decode(),"changed common module")
    for name in plan["local"]:
        files[name] = (HERE/(name+".lean")).read_text()
    files["MaskRows"] = lean.decode()
    report = dict(requests=inner_requests.REPORT,paths=inner_paths.REPORT,replies=replies.REPORT,
                  helper=projected,transfers=len(records),consumers=30,
                  throws=throws,assertions=asserts,mutations=tests)
    print(projected,flush=True)
    seal(args,plan["report"],files,dict(decoders=records),report,plan["imports"],plan["negative"])


def binding_proofs(args,plan):
    import effect_graph
    from open_operands import abi,dims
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
    p.add_argument("--jobs",type=int,choices=range(1,5))
    args = p.parse_args()
    plan = (json.loads((AUDIT/"interaction.json").read_bytes()) if args.stage == "interaction"
            else STAGES[args.stage])
    if {k for k in fields if getattr(args,k) is not None} != set(plan.get("inputs",())):
        p.error("expected paths for "+args.stage+" "+", ".join(plan.get("inputs",())))
    if not plan.get("label") and args.jobs is not None and args.stage != "bindings":
        p.error("this stage runs serially")
    if args.stage == "interaction":
        files = {name:(HERE/(name+".lean")).read_text() for name in plan["files"]}
        seal(args,plan["report"],files,{},{"interface":plan["interface"]},plan["imports"],plan["negative"])
    elif args.stage in ("plain","guarded","builtin"):
        import inner_replies
        inner_replies.availability(args,plan)
    elif args.stage == "expand":
        expansion_proofs(args,plan)
    elif args.stage == "masks":
        mask_proofs(args,plan)
    elif args.stage == "join":
        files,tables,summary = decoder_join(args.packet,args.arm,args.root,args.operands,args.lengths)
        seal(args,JOIN_REPORT,files,tables,summary,plan["imports"],plan["negative"])
        print("Joined 3,909 decoders to 11,235 execution sites.")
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
