"""Connect both linked header entry points to the exact generated Norito source contracts."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from core_expr import Terms, boolean, num, typename
from core_binding import encoded, replay, run_checker
from macho import Image, PIN, require, words
from norito import bind_source, sha, write_json
from release import link_slot_memory_header
from release.acyclic_progress import compile_module, execution_bounds

# The streaming header and CRC API share the signed Norito definition set.
DEFS_SHA256 = "6e9d53c01d6d85d41fc01834bb5a5c752784ba2ef9ee2ba154c4f70ca084dce2"


def observed(image, entries):
    """Lift the guarded bytes actually stored into the indirect Option<Header> slot."""
    terms = Terms()
    ids = {key: row[1] for key, row in entries.items()}
    fid, _, body = entries['inspect_header_bounded']
    symbol = f'_mk_fn{fid}'
    outputs = [num(0, 64)] * 4
    coverage = boolean(False)
    visited = set()
    guards = {}
    for sample, maximum in link_slot_memory_header.bounded_cases():
        trace = link_slot_memory_header.Bounded(image, ids, terms, sample, maximum)
        guard, _, _ = trace.result(symbol)
        visited.update(trace.seen)
        stores = tuple(trace.result_bytes[ix].term for ix in range(32))
        if guard in guards:
            require(guards[guard] == stores, "same symbolic path has different native stores")
            continue
        guards[guard] = stores
        coverage = terms.either(coverage, guard)
        for index in range(4):
            value = num(0, 64)
            for byte in range(8):
                loaded = terms.resize(trace.result_bytes[index*8+byte].term, 64)
                value = terms.op(value, '|||', terms.op(loaded, '<<<', num(8*byte, 64)))
            outputs[index] = terms.select(guard, value, outputs[index])
    require(visited == {(symbol, ix) for ix in range(len(body)//4)}, 'header does not cover every linked word')
    needed = {v.name for v in [coverage, *outputs]}
    retained = []
    for v, expr in reversed(terms.lines):
        if v.name in needed:
            retained.append(f'  let {v.name} : {typename(v.width)} := {expr}')
            needed.update(re.findall(r'\b\w+\b', expr))
    params = '(w s : Nat → BitVec 8) (capacity schemaLen maximum : BitVec 64)'
    values = {'capacity','schemaLen','maximum'}
    intro = [f'def observed {params} : Bool × BitVec 256 :=']
    for name in terms.vars:
        if name not in needed or name in values:
            continue
        match = re.fullmatch(r'(wire|sch)([0-9]+)', name)
        require(match, 'unexpected free native input '+name)
        intro.append(f'  let {name} := {"w" if match[1] == "wire" else "s"} {match[2]}')
    intro.extend(reversed(retained))
    intro.append('  ('+coverage.name+', pack '+' '.join(v.name for v in outputs)+')')
    return '\n'.join(intro), len(guards)


def native_module(image,entries):
    body, paths = observed(image,entries)
    return ('import HeaderWire\nimport Std.Tactic.BVDecide\nset_option maxRecDepth 65536\n'
            'set_option maxHeartbeats 4000000\nnamespace Norito.Release.HeaderContract\n'+body+'\n'
            'theorem observedAgrees (w s : Nat → BitVec 8) (c n m : BitVec 64) :\n'
            '    (observed w s c n m).1 && ((observed w s c n m).2 == wireReply w s c n m) = true := by\n'
            '  unfold observed wireReply valid tagLayout pack\n'
            '  simp only [word, List.range_succ, List.range_zero, List.all_append, List.all_cons,\n'
            '    List.all_nil, Bool.and_true, Bool.true_and, Nat.reduceAdd, Nat.reduceMul]\n'
            '  bv_decide (config := {binaryProofs := false, trimProofs := false, timeout := 300})\n'
            'end Norito.Release.HeaderContract\n'+(HERE.parent/'core_axioms.lean.inc').read_text()+
            '\nrun_cmd checkCoreAxioms `Norito.Release.HeaderContract.observedAgrees true\n'), paths


def native_check(image, entries, stage):
    lib = PIN/'.lake/build/lib/lean'
    compile_module(stage,'HeaderWire',(HERE/'header_wire.lean.inc').read_text(),[stage,lib])
    source,paths = native_module(image,entries)
    stem = stage/'HeaderObserved'; stem.with_suffix('.lean').write_text(source)
    sat = subprocess.check_output(['lake','env','which','cadical'],cwd=PIN,text=True).strip()
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,(stage,lib))),MAKOTO_CORE_LRAT_DIR=str(stage),MAKOTO_CORE_CADICAL=sat)
    subprocess.run(['lean',f'-Dsat.solver={HERE.parent/"core_lrat.sh"}','-DwarningAsError=true','-R',stage,'-o',stem.with_suffix('.olean'),stem.with_suffix('.lean')],env=env,cwd=PIN,check=True)
    subprocess.run(['leanchecker','HeaderObserved'],env=env,cwd=PIN,check=True)
    replay(stage/'problem.cnf',stage/'refutation.lrat')
    return paths


def postcondition(core, fn, name):
    """Lower the exact matched arms of a public frame reader Core postcondition into Lean."""
    clause, = fn['ensures']
    require(clause['origin'] == 'SpecFile', 'expected public header postcondition')
    opened = fn['name']['name'] == 'open_frame'
    ids = {0:'x',1:'u',2:'y',3:'a'} if opened else {0:'x',1:'y',2:'m'}
    def expression(term):
        kind = term['kind']
        if kind == 'Result':
            return 'r'
        op, value = next(iter(kind.items()))
        if op == 'Local':
            return ids[value]
        if op == 'Bound':
            return f'b{value}'
        if op == 'Let':
            binder,rhs,body=value
            return f"(let b{binder['id']} : Int := {expression(rhs)}; {expression(body)})"
        if op == 'Int':
            require(re.fullmatch(r'[0-9]+',value), 'unsupported header integer')
            return f'({value} : Int)'
        if op in ('View','Lift'):
            return expression(value)
        if op == 'Field':
            base, ix = value
            fields = core['types'][base['ty']['Struct']]['Struct']['fields']
            return f'({expression(base)}).f_{fields[ix]["name"]}'
        if op == 'Call':
            fid, args = value
            q = core['spec_fns'][fid]['name']
            require(q['module']=='frame' and q['name'] in ({'declared','valid','offset'} if opened else {'word','metadata','bounded_metadata','declared'}),
                    'unexpected source predicate')
            return '(sf_'+q['name']+' '+' '.join(map(expression,args))+')'
        if op == 'Binary':
            k,a,b = value
            symbol = {'And':'∧','Add':'+','Eq':'=','Ge':'≥','Le':'≤','Sub':'-'}[k]
            return f'({expression(a)} {symbol} {expression(b)})'
        if op == 'Not':
            return '(¬'+expression(value)+')'
        if op == 'SeqLen':
            return '(Makoto.Seq.len '+expression(value)+')'
        if op == 'SeqIndex':
            return '(Makoto.Seq.get '+' '.join(map(expression,value))+')'
        if op == 'Forall':
            binders,body = value
            binder, = binders
            low,high = map(expression,binder['range'])
            b = f'b{binder["id"]}'
            return f'(∀ {b} : Int, {low} ≤ {b} ∧ {b} < {high} → {expression(body)})'
        raise ValueError('unsupported public header contract '+op)
    args = '(u a : Int) ' if opened else '(m : Int) ' if name=='boundedPost' else ''
    record = 'Frame' if opened else 'Header'
    result, arms = clause['prop']['kind']['Match']
    positive,negative = arms
    require(expression(result)=='r' and negative['pattern']=='None','invalid header option arms')
    binder=positive['pattern']['Some']
    require(core['types'][binder['ty']['Struct']]['Struct']['name']=={'module':'frame','name':record},
            'unexpected result type')
    return (f'def {name} (x y : List Int) {args}(r : Option T_{record}) : Prop :=\n  match r with\n'
            f'  | some b{binder["id"]} => {expression(positive["body"])}\n  | none => {expression(negative["body"])}\n')


def public_contracts(core,entries):
    source = ['import HeaderSource','namespace Norito.Release.HeaderContract','open MakotoPkg.m_frame']
    for fn, declaration in [('inspect_header','defaultPost'),('inspect_header_bounded','boundedPost')]:
        source.append(postcondition(core,core['fns'][entries[fn][0]],declaration))
    return '\n'.join(source)+'\nend Norito.Release.HeaderContract\n'


def inputs(imagefile,corefile,artifact,ofuda,definitions):
    from norito import digest
    canonical = artifact.read_bytes()
    model = corefile.read_bytes()
    cert = json.loads(ofuda.read_bytes())
    require(model in (canonical,canonical+b'\n'), 'header proof requires exact canonical release Core')
    require(cert['core']==digest('core',canonical) and cert['artifact']['digest']==digest('artifact',canonical) and
            cert['artifact']['size']==len(canonical), 'source certificate does not identify this header Core')
    defs = definitions.read_bytes()
    require(cert['definitions']==digest('definitions',defs) and sha(defs)==DEFS_SHA256, 'wrong generated source definitions')
    obligations=cert['obligations']
    require(cert['stage']=='S0' and cert['summary']=={'total':len(obligations),'proved':len(obligations),'open':0,'assumed':0} and
            not cert['assumptions'] and all(o['status']=='proved' and o['evidence'] for o in obligations),'source proofs incomplete')
    by_entry={}
    for n in ('frame::inspect_header','frame::inspect_header_bounded'):
        selected=[o['id'] for o in obligations if o['id'].startswith(n+'#') and o['class']=='postcondition']
        require(selected, 'missing source postcondition for '+n)
        by_entry[n]=selected
    image,core=Image(imagefile),json.loads(canonical)
    entries,bound=link_slot_memory_header.binding(image,core)
    return image,core,entries,dict(image_sha256=sha(image.data),core_sha256=sha(model),core=cert['core'],
                                   ofuda=digest('ofuda',ofuda.read_bytes()),definitions=cert['definitions'],
                                   source_sha256=sha(defs),checked_core_clauses=bound,postconditions=by_entry)


def run(imagefile,corefile,artifact,ofuda,definitions,stage,source_replay):
    image,core,entries,binding=inputs(imagefile,corefile,artifact,ofuda,definitions)
    def signed_identity():
        return bind_source(image,corefile.read_bytes(),artifact.read_bytes(),ofuda.read_bytes(),source_replay.read_bytes())
    signed = signed_identity()
    stage=stage.resolve(); stage.mkdir(parents=True,exist_ok=True)
    # Recompute the reached native words, linked read helper, scope and wrapper tail transfer.
    bounds=stage/'bounds'; native=stage/'header'; execution_bounds(image,core,bounds)
    old=link_slot_memory_header.streaming(image,core,native,bounds)
    distinct=native_check(image,entries,stage)
    defs=stage/'MakotoPkg/Defs.lean'; defs.parent.mkdir(exist_ok=True); defs.write_bytes(definitions.read_bytes())
    lib=PIN/'.lake/build/lib/lean'; search=[stage,native,bounds,lib]
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,search)))
    subprocess.run(['lean','-DautoImplicit=false','-Dlinter.unusedVariables=false','-DmaxRecDepth=4096','-DwarningAsError=true',
                    '-R',stage,'-o',defs.with_suffix('.olean'),defs],cwd=PIN,env=env,check=True)
    subprocess.run(['leanchecker','MakotoPkg.Defs'],cwd=PIN,env=env,check=True)
    source=compile_module(stage,'HeaderSource',(HERE/'header_source.lean.inc').read_text(),search)
    source_clauses=compile_module(stage,'HeaderContracts',public_contracts(core,entries),search)
    link=(HERE/'header_link.lean.inc').read_text().replace('WRAPPER_PC',str(entries['inspect_header'][1])).replace('HEADER_PC',str(entries['inspect_header_bounded'][1]))
    joined=compile_module(stage,'HeaderLink',link,search)
    require(inputs(imagefile,corefile,artifact,ofuda,definitions)[3]==binding and signed_identity()==signed,'header proof inputs changed')
    report=binding|dict(source=signed,entries={n:{'id':fid,'address':pc,'bytes':len(raw),'machine_sha256':sha(raw)} for n,(fid,pc,raw) in entries.items()},
                        symbolic_paths=distinct,reachable_header_words=old['reachable_header_words'],domain=old['domain'],
                        source_equivalence_sha256=source,generated_postconditions_sha256=source_clauses,source_native_join_sha256=joined,
                        projection_sha256=sha((stage/'HeaderObserved.lean').read_bytes()),dimacs_sha256=sha((stage/'problem.cnf').read_bytes()),
                        lrat_sha256=sha((stage/'refutation.lrat').read_bytes()),equality_boundary_control=old['mutation'],
                        checks=['Lean','independent leanchecker for every bridge module','independent RUP replay of both linked symbolic proofs'],
                        theorems=['Norito.Release.HeaderContract.'+n for n in ('boundedSourceReturn','boundedDecoded','defaultDecoded','defaultSourceReturn')])
    write_json(stage/'header-source.json',report)
    return report


def range_evidence(image, core):
    """Check the linked bytes and independently bind the immutable table read."""
    fid = json.loads(run_checker("release/frame_checks", ["range-entry"], [encoded(core)]))
    base, raw = image.core_entries(core)[fid]
    segment = image._segment_named("__TEXT")
    layout = [base, segment[1], segment[3], segment[4]]
    routine = json.dumps(core["fns"][fid], sort_keys=True).encode()
    templates = [HERE / (name + ".lean.inc") for name in
                 ("streaming_range", "streaming_range_loop", "streaming_range_entry", "streaming_crc/Range")]
    templates.append(HERE / "streaming_crc/Report.json.in")
    packet = run_checker("release/streaming_crc", [], [encoded(layout), raw, image.data, routine], trailing=templates)
    source, report = json.loads(packet)
    require(report["image_sha256"] == sha(image.data) and report["core_routine_sha256"] == sha(routine)
            and report["start"] == base and report["function_sha256"] == sha(raw)
            and report["table_sha256"] == sha(image.read(report["table"], 128))
            and report["source_sha256"] == sha(source.encode()), "CRC range evidence changed")
    return source, report


def linked_range(image, core, out):
    out = Path(out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    source, report = range_evidence(image, core)
    digest = compile_module(out, "StreamingRange", source, [out, PIN / ".lake/build/lib/lean"])
    require(digest == report["source_sha256"], "native range proof changed during replay")
    write_json(out / "streaming-range.json", report)
    return report


def range_inputs(imagefile, corefile, defsfile, native):
    core = corefile.read_bytes()
    source, expected = range_evidence(Image(imagefile), json.loads(core))
    facts = dict(core=sha(core), definitions=sha(defsfile.read_bytes()), expected=expected,
                 report=json.loads((native/'streaming-range.json').read_bytes()))
    return json.loads(run_checker('release/frame_checks', ['range-source'], [
        encoded(facts), source.encode(), (native/'StreamingRange.lean').read_bytes()]))


def range_source(imagefile, corefile, defsfile, native, out):
    """Check every module afresh and record the exact source and object digests."""
    imagefile,corefile,defsfile,native,out = (Path(p).resolve() for p in (imagefile,corefile,defsfile,native,out))
    hashes = range_inputs(imagefile,corefile,defsfile,native)
    out.mkdir(parents=True,exist_ok=True)
    library = PIN/".lake/build/lib/lean"
    with tempfile.TemporaryDirectory(dir=out) as temporary:
        work = Path(temporary)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,(work,library))))
        objects = {}
        logs = []

        def compile_one(name, source, options=()):
            stem = work.joinpath(*name.split("."))
            stem.parent.mkdir(parents=True,exist_ok=True)
            file = stem.with_suffix(".lean")
            file.write_bytes(source.read_bytes())
            obj = stem.with_suffix(".olean")
            result = subprocess.run(["lean","-DwarningAsError=true",*options,"-R",work,"-o",obj,file],
                                    cwd=PIN,env=env,capture_output=True,text=True)
            if result.returncode:
                raise ValueError(result.stdout+result.stderr)
            logs.append(result.stdout+result.stderr)
            subprocess.run(["leanchecker",name],cwd=PIN,env=env,check=True)
            objects[name] = sha(obj.read_bytes())

        compile_one("MakotoPkg.Defs",defsfile,("-DautoImplicit=false", "-Dlinter.unusedVariables=false", "-DmaxRecDepth=4096"))
        contract = PIN/"audit/Norito/Crc64Contract.lean"
        compile_one("audit.Norito.Crc64Contract",contract)
        compile_one("StreamingRange",native/"StreamingRange.lean")
        bridge = HERE/"streaming_range_contract.lean.inc"
        compile_one("StreamingContract",bridge)
        require(range_inputs(imagefile,corefile,defsfile,native) == hashes, "CRC bridge inputs changed during replay")
        report = dict(hashes, bridge_source_sha256=sha(bridge.read_bytes()),
                      crc_contract_source_sha256=sha(contract.read_bytes()), replayed_modules=objects)
        # Retain the full import closure generated here, including its exact
        # package definitions. Publish the receipt after moving the proof files.
        for file in sorted(work.rglob("*")):
            if file.is_file():
                dest = out/file.relative_to(work)
                dest.parent.mkdir(exist_ok=True,parents=True)
                file.replace(dest)
        (out/"source-bridge.log").write_text("".join(logs))
        write_json(out/"source-bridge.json",report)
        return report


if __name__ == "__main__" and sys.argv[1:2] == ["--range"]:
    cli = argparse.ArgumentParser(prog="streaming_range_contract.sh", description="Replay the signed seeded CRC range.")
    cli.add_argument("--range-only", action="store_true", help="generate and replay the linked loop proof")
    for key in ("image","core","out"):
        cli.add_argument("--"+key,required=True,type=Path)
    for key in ("defs","native"):
        cli.add_argument("--"+key,type=Path)
    args = cli.parse_args(sys.argv[2:])
    if args.range_only:
        if args.defs or args.native:
            cli.error("--range-only does not consume --defs or --native")
        result = linked_range(Image(args.image), json.loads(args.core.read_bytes()), args.out)
        print(result["exact_linked_instruction_count"])
    else:
        if not args.defs or not args.native:
            cli.error("the signed source bridge requires --defs and --native")
        print(range_source(args.image,args.core,args.defs,args.native,args.out)["theorem"])
    sys.exit(0)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ('image','core','artifact','ofuda','definitions','source_replay','out'):
        parser.add_argument(name,type=Path)
    args=parser.parse_args()
    args.out.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryDirectory(dir=args.out,prefix='.checking-') as tmp:
        stage=Path(tmp)/'proofs'
        report=run(args.image,args.core,args.artifact,args.ofuda,args.definitions,stage,args.source_replay)
        dest=Path(tempfile.mkdtemp(dir=args.out,prefix='proofs-'))
        stage.replace(dest)
        write_json(args.out/'header-source.json',dict(report,proof_directory=dest.name))
    print('Verified both public header results on all supported slice inputs.')
