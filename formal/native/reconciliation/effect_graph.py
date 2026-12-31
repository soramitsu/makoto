"""Project the execution effects of every target reached from the inner decoders."""
import argparse
from collections import Counter
from pathlib import Path
from typing import NamedTuple
import json
import re
import sys

from dispatch_audit import DecoderSignatures
import operand_proofs as proof
from operand_proofs import abi, check, read

encode = DecoderSignatures.encode
REPORT = "40cd78e10f0ab03c3768a409df5501ba06f633701a408e3940c8f0fba0800316"
ROWS = proof.HERE/"effect_flow/Rows.lean.in"
IMPORTS = "import EffectRows\nopen NiuePay.EffectGraph"
FALSE = [
    "lower (.fork 0 1) = .branch 0 1",
    "generated (.invoke 4 0 true) (.result 0 true false) = some (.live 4)",
    "generated (.invoke 4 0 false) (.result 0 true false) = some (.stopped true)",
    "source (.call 1 true 3) (.result 2 false false) = some (.live 3)",
    "source (.call 0 false 3) (.result 0 false true) = some (.live 3)",
    "inside 1 (.fork 0 1) = true",
    "p0.c = []",
]


UNOBSERVED = set("""
ABS ASR Abs Align BigEndianReverse DIV EOR LSL LSR MOD Max Min Real Replicate
SInt SignExtend UInt ZeroExtend bits constraint div negate not not_bool not_vec pow2
range vector Elem_set Elem_read Bit Zeros FPZero __UNKNOWN_bits
""".split())


def sources(a):
    _, doc = proof.pinned(a.arm/"compiler/execution-formals",abi.REPORT)
    sigs = json.loads(doc["signatures.json"])
    prior, labels = proof.pinned(a.inner/"join",proof.JOIN_REPORT)
    check(prior["signatures"]==abi.REPORT,"unrelated sites")
    sites = json.loads(labels["labels.json"])
    check(len(sites)==11235 and len(sigs)==2573 and
          {k for _,_,k in sites}==sigs.keys(),"coverage")
    tree = a.packet/"inputs/new/arm-v9.4-a"
    pins = abi.source.pin.arm(tree,"new")[0]["inputs"]
    files = {k:read(tree/k,12<<20,p).decode() for k,p in pins}
    decls,_ = abi.source_syntax(files)
    return sigs,sites,labels,decls


def inputs(a):
    sigs,sites,_,decls = sources(a)
    model = read(a.arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",512<<20,abi.dec.MODEL)
    spans = abi.census.index(model)
    return sigs, sites, {k:decls[k].body for k in sigs}, {k:model[spans[k]].decode() for k in sigs}


def body(text,c):
    """Read a structured execution body, preserving the language-specific tree."""
    mode = b":effect-c" if c else b":effect-s"
    data = proof.run_checker("reconciliation/helper_syntax",[],[mode,text.encode()])
    return proof.freeze(json.loads(data))


def walk(e):
    if not isinstance(e,tuple) or not e:
        return
    for x in e:
        yield from walk(x)
    if isinstance(e[0],str):
        yield e


def parse(sigs, texts, bodies):
    s, c = {}, {}
    sn, cn, writes = Counter(), Counter(), set()
    for k,sig in sigs.items():
        s[k],c[k] = body(texts[k],False), body(bodies[k],True)
        sn.update(e[1] for e in walk(s[k]) if e[0]=="call")
        ins = list(walk(c[k]))
        cn.update(e[1] for e in ins if e[0]=="call")
        local = {x[1] for x in ins if x[0]=="declare"} | {v[1] for v in sig["parameters"]}
        writes.update(x[1] for x in ins if x[0] in ("ref","assign") and
                      x[1].split(".")[0] not in local and not re.fullmatch("zghz3[0-9]+",x[1])
                      and x[1]!="have_exception")
    names = {encode(x) for x in sn if encode(x) in cn and x not in UNOBSERVED}
    omitted = dict(sail={k:n for k,n in sn.items() if encode(k) not in names
                         and k not in ("assert","throw","return")},
                   c={k:n for k,n in cn.items() if k not in names and k!="sail_assert"})
    check(len(names)==459 and len(writes)==48,"unexpected operation vocabulary")
    return s,c,names | {"assert"},writes,omitted


def flow(mode, data):
    return proof.run_checker("reconciliation/effect_flow",[mode],[data])


class Projection(NamedTuple):
    trace: tuple
    normalized: tuple
    casts: tuple
    wraps: tuple
    narrow: tuple
    assumptions: dict
    coverage: tuple


def project_terms(names,writes,rows,c):
    packet = proof.serialized([sorted(names),sorted(writes),rows])
    return flow("terms-c" if c else "terms-s",packet)


def projections(names,writes,rows,c):
    results = json.loads(project_terms(names,writes,rows,c))
    check(len(results)==len(rows),"missing value projection")
    for row in results:
        trace,normalized,casts,wraps,narrow,guards,coverage = proof.freeze(row)
        yield Projection(trace,normalized,casts,wraps,narrow,dict(guards),coverage)


def project(sig,names,writes,block,c):
    value, = projections(names,writes,[(sig,block)],c)
    return value


def evidence(sigs,s,c,names,writes):
    order = sorted(sigs)
    rows = [(k,sigs[k]["finite"],s[k],c[k]) for k in order]
    graphs,ids,folds,checked = json.loads(flow("project",proof.serialized(
        [sorted(names),sorted(writes),rows])))
    index = dict(zip(order,ids,strict=True))
    by_target = dict(zip(order,folds,strict=True))
    reductions = []
    # Recheck folded names against the original syntax, including dead
    # arms and shadowing. The packet preserves signature order here.
    for k,sig in sigs.items():
        if not by_target[k]:
            continue
        tests = [proof.freeze(f) for f in by_target[k]]
        used = {x[1] for q,_ in tests for x in walk(q) if x[0]=="var"}
        check(used <= sig["finite"].keys(),"guard without parameter bounds")
        for x in walk(s[k]):
            if x[0] in ("assign","each","let") and x[1] in used:
                check(x==("assign",x[1],("var",x[1]),True),"mutable parameter")
            if x[0]=="tuple" and isinstance(x[1],tuple):
                check(not used.intersection(x[1]),"tuple shadow")
        reductions.append((k,{x:sig["finite"][x] for x in used},tests))
    return [proof.freeze(pair) for pair in graphs],index,reductions,sorted(checked)


def generate(graphs,index):
    packet = proof.serialized([graphs,list(index.items())])
    raw = proof.run_checker("reconciliation/effect_flow",["rows"],[packet,ROWS.read_bytes()])
    header,source = raw.decode().split("\n",1)
    keys,counts = json.loads(header)
    return keys,Counter(counts),dict(
        EffectGraph=(proof.HERE/"EffectGraph.lean").read_text(),EffectRows=source)


def main():
    a = proof.options(__doc__,["packet","arm","inner"])
    sigs,sites,texts,bodies = inputs(a)
    s,c,names,writes,omitted = parse(sigs,texts,bodies)
    graphs,index,folds,checked = evidence(sigs,s,c,names,writes)
    keys,ops,files = generate(graphs,index)
    count = sum(len(f) for _,_,f in folds)
    check((len(graphs),sum(ops.values()),count,len(checked))==(933,33743,68,179),"coverage")
    report = dict(model=abi.dec.MODEL,signatures=abi.REPORT,join=proof.JOIN_REPORT,
                  targets=len(index),calls=len(sites),graphs=len(graphs),folds=count,
                  nodes=sum(ops.values()),pending=len(checked),keys=len(keys),
                  branches=ops["?"],actions=sum(ops[k] for k in keys))
    tables = dict(graphs=graphs,targets=index,keys=keys,writes=sorted(writes),
                  omitted=omitted,pending=checked,reductions=folds,counts=ops,
                  sites=[index[k] for _,_,k in sites])
    print(report,flush=True)
    proof.seal(a,REPORT,files,tables,report,IMPORTS,FALSE)


VALUE_REPORT = "1ac9e413ffc039913458baadd3319d9886c0747b24c121551b65aef4227a65ac"
VALUE_IMPORTS = "import EffectValueRows\nopen NiuePay.EffectProgram"
VALUE_FALSE = [
    "indices true 0 2 = [0,1]",
    "indices false 2 0 = [2,1]",
    "indices false (-1) 0 = [-1]",
    "resume ((.raised, 3) : Result Nat) (fun _ => (.normal,4)) = (.normal,4)",
    "resume ((.abort, 3) : Result Nat) (fun _ => (.normal,4)) = (.raised,3)",
    "resume ((.normal, 3) : Result Nat) (fun _ => (.raised,4)) = (.normal,3)",
]


def value_check(mode,rows):
    packet = proof.serialized(rows)
    return json.loads(proof.run_checker("reconciliation/effect_scope",[mode],[packet]))


def scope(arity,trace):
    result, = value_check("scope",[(arity,trace)])
    return result


def compare_values(sigs,keys,names,writes,sail,c,graphs,index,sites):
    source = projections(names,writes,[(sigs[k],sail[k]) for k in keys],False)
    generated = projections(names,writes,[(sigs[k],c[k]) for k in keys],True)
    pairs = {}
    rows = []
    for k,left,right in zip(keys,source,generated,strict=True):
        pairs[k] = left.normalized,right.normalized
        rows.append((k,len(sigs[k]["parameters"]),sigs[k]["file"],*pairs[k],
                     right.casts,right.wraps,graphs[index[k]][0]))
    stats,family,casts,widths,matched = value_check("compare",[rows,sites])
    return pairs,stats,family,casts,widths,matched


def value_controls(pairs,sigs,names,writes,ss,cs):
    fixtures = proof.HERE/"effect_scope"
    edits = json.loads((fixtures/"edits.json").read_bytes())
    rejects = json.loads((fixtures/"rejects.json").read_bytes())
    check((len(edits),len(rejects))==(9,4),"value controls")
    changed = value_check("edits",[((cs if c else ss)[k],old,new) for k,c,old,new in edits])
    results = []
    for (k,c,old,new),raw in zip(edits,changed,strict=True):
        tree = body(raw,c)
        try:
            value = project(sigs[k],names,writes,tree,c)
            ok = value.normalized==pairs[k][int(c)]
        except ValueError:
            ok = False
        check(not ok,"undetected "+old)
        results.append((k,old,new))
    for kind,malformed in rejects:
        try:
            scope(1,malformed)
        except ValueError:
            results.append((kind,malformed))
        else:
            raise ValueError("accepted "+kind)
    return results


def programs(pairs):
    raw = proof.run_checker("reconciliation/effect_programs",["programs"],
        [proof.serialized(sorted(pairs.items())),(proof.HERE/"effect_programs/Programs.lean.in").read_bytes()])
    header,source = raw.decode().split("\n",1)
    symbols,actions,n,terms = json.loads(header)
    return source,symbols,actions,n,terms


def run_values():
    a = proof.options("Compare the normalized execution computations.",
                      ["packet","arm","inner","graph"])
    sigs,sites,texts,bodies = inputs(a)
    _,g = proof.pinned(a.graph,REPORT)
    _,old = proof.pinned(a.inner/"effects",proof.COUNT_REPORT)
    prior = set(json.loads(old["targets.json"]))
    graphs,index = (json.loads(g[f+".json"]) for f in ("graphs","targets"))
    check(set(index)==set(sigs) and prior<=sigs.keys() and len(prior)==64,"prior coverage")
    sail,c,names,writes,_ = parse(sigs,texts,bodies)
    keys = sorted(sigs.keys()-prior)
    pairs,stats,family,casts,widths,matched = compare_values(
        sigs,keys,names,writes,sail,c,graphs,index,sites)
    check((len(pairs),len(matched))==(2509,11059),"different coverage")
    negative = value_controls(pairs,sigs,names,writes,texts,bodies)
    source,symbols,actions,n,terms = programs(pairs)
    files = dict(EffectProgram=(proof.HERE/"EffectProgram.lean").read_text(),EffectValueRows=source)
    report = dict(model=abi.dec.MODEL,signatures=abi.REPORT,join=proof.JOIN_REPORT,
                  graph=REPORT,prior=proof.COUNT_REPORT,calls=len(matched),programs=n,
                  terms=terms,counts=stats,targets=len(pairs),sources=family,casts=sum(casts.values()),
                  masked=len(widths),changes=len(negative))
    tables = dict(targets={k:x for k,(x,_) in pairs.items()},indices=matched,symbols=symbols,
                  actions=actions,widths=widths,casts=casts,controls=negative)
    print(report,flush=True)
    proof.seal(a,VALUE_REPORT,files,tables,report,VALUE_IMPORTS,VALUE_FALSE)


WORD_CHECKS = proof.HERE/"word_checks"
WORD_PROOFS = json.loads((WORD_CHECKS/"proofs.json").read_bytes())
RUNTIME_REPORT = WORD_PROOFS["runtime"]["report"]


def size_choices(a):
    tree = a.packet/"inputs/new/arm-v9.4-a"
    pins = dict(abi.source.pin.arm(tree,"new")[0]["inputs"])
    stubs = read(tree/"src/stubs.sail",12<<20,pins["src/stubs.sail"]).decode()
    model = read(a.arm/"compiler/fixed/arm-v9.4-a/c/armv9.c",512<<20,abi.dec.MODEL)
    spans = abi.census.index(model)
    return [stubs,{k:model[spans[k]].decode() for k in ("zCPYSizzeChoice","zSETSizzeChoice")}]


def run_words(mode):
    """Supply pinned source and syntax to the native word checks and replay their proof."""
    plan = WORD_PROOFS[mode]
    runtime = mode == "runtime"
    paths = ["packet","arm","inner","values"] + ([] if runtime else ["runtime"])
    a = proof.options("Check fixed-width "+mode+" evidence.",paths)
    _,val = proof.pinned(a.values,VALUE_REPORT)
    if not runtime:
        _,run = proof.pinned(a.runtime,RUNTIME_REPORT)
    sigs,_,texts,bodies = inputs(a)
    targets = json.loads(val["targets.json"])
    rows = [[k,sigs[k],texts[k],bodies[k]] for k in sorted(targets)]
    if runtime:
        widths = json.loads(val["widths.json"])
        packet = [sorted(widths.items()),json.loads(val["actions.json"]),rows]
        extra = [proof.serialized(size_choices(a))]
    else:
        for row in rows:
            row.extend([body(row[3],True),targets[row[0]]])
        packet,extra = rows,[]
    template = WORD_CHECKS/(mode.capitalize()+".lean.in")
    raw = proof.run_checker("reconciliation/word_checks",[mode+"-report"],
                            [proof.serialized(packet),template.read_bytes(),*extra])
    header,source = raw.decode().split("\n",1)
    facts,tables = json.loads(header)
    files = dict(EffectProgram=val["EffectProgram.lean"].decode())
    if runtime:
        files.update(EffectRuntime=(proof.HERE/"EffectRuntime.lean").read_text(),
                     EffectRuntimeRows=source)
        report = dict(model=abi.dec.MODEL,values=VALUE_REPORT,**facts)
        print(report,flush=True)
    else:
        files.update(EffectRuntime=run["EffectRuntime.lean"].decode(),EffectWidthRows=source)
        report = dict(values=VALUE_REPORT,runtime=RUNTIME_REPORT,**facts)
        print(report["targets"],report["conversions"],"fixed-width sites",flush=True)
    proof.seal(a,plan["report"],files,tables,report,plan["imports"],plan["negative"])


RANGE_PROOF = json.loads((proof.HERE/"effect_bounds/proof.json").read_bytes())
RANGE_REPORT = RANGE_PROOF["report"]
CONVERSIONS = proof.HERE/"conversion_trials"
CONVERSION_REPORT = RANGE_PROOF["conversion"]


def conversion(mode,patterns,*extra):
    return proof.run_checker("reconciliation/conversion_trials",[mode],[patterns,*extra])


def range_module(patterns):
    return conversion("lean",proof.serialized(patterns),
                      (CONVERSIONS/"Prelude.lean.in").read_bytes(),
                      (CONVERSIONS/"Converted.lean.in").read_bytes()).decode()


def conversion_trials(patterns,library=None):
    if library is None:
        raw = conversion("trials",patterns)
    else:
        raw = conversion("check",patterns,library["sail.c"],library["sail.h"],
                         (CONVERSIONS/"convert.c.in").read_bytes())
    header,body = raw.split(b"\n",1)
    split,ends,inside,outside = json.loads(header)
    check(0<split<len(body),"conversion trial framing")
    return body[:split],body[split:],ends,inside,outside


def conversions(argv):
    """Link the LP64 conversion observer or check its pinned archive."""
    import terminal_boot as runtime
    p = argparse.ArgumentParser(description=conversions.__doc__)
    for k in ("packet","ranges","object","gmp"):
        p.add_argument("--"+k,type=Path,required=k in ("packet","ranges"))
    p.add_argument("--clang",type=Path,default=Path("/usr/bin/clang"))
    group = p.add_mutually_exclusive_group(required=True)
    group.add_argument("--archive",type=Path)
    group.add_argument("--out",type=Path)
    a = p.parse_args(argv)
    _,rows = proof.pinned(a.ranges,RANGE_REPORT)
    library = runtime.library(a.packet)
    runtime.shift_runtime("patch",library["sail.c"])
    patterns = rows["patterns.json"]
    driver = (CONVERSIONS/"trial.c.in").read_bytes()
    raw,answers,endpoints,normal,outside = conversion_trials(patterns,library)
    if a.out:
        check(a.object and a.gmp,"supply --object and --gmp")
        got,exe = runtime.link(library,a.object,a.gmp.resolve(),a.clang.resolve(),driver,raw)
        check(got==answers,"native conversion mismatch")
    else:
        exe = json.loads(read(a.archive/"report.json",1<<16,CONVERSION_REPORT))["exe"]
    ids = proof.serialized([runtime.OBJECT,exe,runtime.SHIFT_BASE,RANGE_REPORT])
    meta = conversion("report",patterns,ids,driver)
    print("LP64",proof.digest(meta),endpoints,"endpoints",normal,"round trips",outside,"outside")
    if a.out:
        check(a.out.parent.is_dir(),"missing conversion output directory")
    proof.publish(a,CONVERSION_REPORT,{"trial.c":driver,"inputs.txt":raw,
                                      "results.txt":answers,"report.json":meta})


def range_tables(total,sigs,targets,c,names,writes,labels,sites):
    keys = sorted(targets)
    declarations = []
    for k in keys:
        # Object identity is lost when serializing. Count distinct parsed
        # nodes independently of the symbolic visitor in effect_flow.
        nodes = [id(q[2]) for q in walk(c[k])
                 if q[:2]==("call","CONVERT_OF:mach_int:sail_int")]
        check(len(nodes)==len(set(nodes)),"unvisited cast "+k)
        declarations.append([k,sigs[k],targets[k],len(nodes)])
    traces = project_terms(names,writes,[(sigs[k],c[k]) for k in keys],True)
    packet = proof.serialized([total,declarations,labels,sites])
    result = proof.run_checker("reconciliation/effect_bounds",["audit"],[packet,traces])
    header,guards,tables = result.split(b"\n",2)
    return json.loads(header),guards+b"\n",json.loads(tables)


def run_ranges():
    """Propagate bounds to machine integer narrowing visits in the effect projection."""
    a = proof.options(run_ranges.__doc__,["packet","arm","inner","values","runtime"])
    _,r = proof.pinned(a.runtime,RUNTIME_REPORT)
    _,v = proof.pinned(a.values,VALUE_REPORT)
    _,join = proof.pinned(a.inner/"join",proof.JOIN_REPORT)
    targets = json.loads(v["targets.json"])
    sigs,labels,texts,bodies = inputs(a)
    tree = a.packet/"inputs/new/arm-v9.4-a"
    pins = abi.source.pin.arm(tree,"new")[0]["inputs"]
    sail = [read(tree/name,12<<20,pin).decode() for name,pin in pins]
    raw = proof.serialized([sail,[bodies[k] for k in targets]])
    total = json.loads(proof.run_checker("reconciliation/effect_bounds",["inventory"],[raw]))
    _,c,names,writes,_ = parse(sigs,texts,bodies)
    facts,guards,tables = range_tables(total,sigs,targets,c,names,writes,labels,
                                       json.loads(join["sites.json"]))
    report = dict(values=VALUE_REPORT,runtime=RUNTIME_REPORT,join=proof.JOIN_REPORT,**facts)
    print(report,flush=True)
    files = {k:r[k+".lean"].decode() for k in ("EffectProgram","EffectRuntime")}
    files["EffectRanges"] = (proof.HERE/"EffectRanges.lean").read_text()
    files["EffectRangeRows"] = range_module(tables["patterns"])
    proof.seal(a,RANGE_REPORT,files,tables,report,RANGE_PROOF["imports"],RANGE_PROOF["negative"],
               blobs={"guards.json":guards})


JOINT_REPORT = "61f3927dbf9a2d17caf7ef0df65e390cd7f748b5f8d2a7908a0a52aefcf4f066"
JOINT = "reconciliation/joint_projection"


def joint_projection(a):
    """Supply independently regenerated syntax and effect observations to Makoto."""
    import integrated_build as build
    from integrated_build import Policy as policy
    sigs,calls,labels,decls = sources(a)
    text = {k:decls[k].body for k in sigs}
    model,_,_ = build.inputs(a.packet,a.arm)
    revised,_ = policy.apply(model,policy.select(policy.source(a.packet)[0]))
    raw = proof.run_checker(JOINT,["catalog"],[labels["headers.json"],labels["labels.json"],
        proof.serialized(text),build.original(a.arm),model,revised],trailing=[policy.MODEL])
    definitions,partition = raw.split(b"\n",1)
    definitions += b"\n"
    bodies,prior,keys = json.loads(partition)
    del raw,partition,model,revised
    print("Identical C definitions",len(json.loads(definitions)),flush=True)
    left,right,ops,writes,omitted = parse(sigs,text,bodies)
    rows,index,folds,checked = evidence(sigs,left,right,ops,writes)
    earlier = [proof.count_target(k,decls[k],bodies[k],sigs[k]) for k in prior]
    pairs,_,_,_,_,matched = compare_values(sigs,keys,ops,writes,left,right,rows,index,calls)
    module,symbols,actions,n,terms = programs(pairs)
    _,graph = proof.pinned(a.effects/"graph",REPORT)
    _,old = proof.pinned(a.inner/"effects",proof.COUNT_REPORT)
    _,values = proof.pinned(a.effects/"values",VALUE_REPORT)
    parents = dict(build=build.REPORT,policy=policy.REPORT,signatures=abi.REPORT,
                   labels=proof.JOIN_REPORT,graph=REPORT,values=VALUE_REPORT,counts=proof.COUNT_REPORT)
    report = proof.run_checker(JOINT,["report"],[
        proof.serialized(parents),definitions,labels["labels.json"],
        proof.serialized([rows,index,folds,checked,omitted,sorted(writes),earlier]),
        proof.serialized(pairs),proof.serialized([symbols,actions,matched,n,terms]),module.encode(),
        *(graph[k+".json"] for k in ("graphs","targets","reductions","pending","omitted","writes")),
        old["rows.json"],graph["sites.json"],
        *(values[k+".json"] for k in ("targets","symbols","actions","indices")),
        values["EffectValueRows.lean"]])
    return {"report.json":report,"definitions.json":definitions}


if __name__=="__main__":
    if sys.argv[1:2]==["--run-values"]:
        del sys.argv[1]
        run_values()
    elif sys.argv[1:2]==["--run-ranges"]:
        del sys.argv[1]
        run_ranges()
    elif sys.argv[1:2]==["--conversion"]:
        conversions(sys.argv[2:])
    elif sys.argv[1:2]==["--joint"]:
        del sys.argv[1]
        a = proof.options("Compare execution projections across both builds.",["packet","arm","effects","inner"])
        data = joint_projection(a)
        print("Matched execution projections",proof.digest(data["report.json"]))
        proof.publish(a,JOINT_REPORT,data)
    elif sys.argv[1:2] in (["--run-runtime"],["--run-widths"]):
        run_words(sys.argv.pop(1)[6:])
    else:
        main()
