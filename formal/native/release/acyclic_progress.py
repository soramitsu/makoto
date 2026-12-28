"""Compose actual release reader and collection calls with their verified terminating callees."""
import argparse
import functools
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from core_binding import encoded, run_checker
from flow import PIN, linkage, words
from macho import Image, require
from norito import sha, write_json
from release.control_bounds import successors, table_source

CALLERS = {
    'collections::open_sequence', 'collections::open_map', 'collections::open_entries',
    'collections::next_element', 'collections::next_entry',
    'collections::empty_and_multi_element_sequences', 'collections::map_entry_boundaries',
    'payload::read_length', 'payload::read_count', 'payload::read_field', 'payload::read_bytes',
    'payload::read_option', 'payload::read_result', 'payload::get_span', 'payload::get_tagged',
    'payload::read_string', 'payload::valid_utf8', 'simdutf8::invalid_span_and_empty_span',
}
PREFIX = 'payload::get_prefix'
UTF = 'simdutf8::valid_utf8'
UTF_CAP = 88 * (2**64 - 1) + 404


def scan_claims(image, start, body, loans, **details):
    """Observe every successor for one byte scan and request its two Lean modules."""
    imports, probes = linkage(image)
    entries = set(image.starts)
    transfers = [successors(start+4*i,w,imports,probes,entries,None) for i,w in enumerate(words(body))]
    data = dict(start=start,graph=transfers,**details)
    pkg = HERE/'parse_paths'
    if details.get('mode') == 'frame':
        args, progress, model = 'FrameArguments', 'Frame', 'frame_open_progress'
    else:
        args, progress, model = 'Arguments', 'Progress', 'literal_parse_progress'
    templates = [HERE.parent/'core_axioms.lean.inc',pkg/(args+'.lean.inc'),HERE/'scan_bytes.lean.inc',
                 HERE/(model+'.lean.inc'),pkg/(progress+'.lean.inc')]
    return json.loads(run_checker('release/parse_paths', [], [encoded(data),body,loans.encode()],trailing=templates))


def graph(image, core, domains):
    by_name = {}
    for fid, (pc, data) in image.core_entries(core).items():
        name = core['fns'][fid]['name']
        by_name[name['module'] + '::' + name['name']] = (pc, data)
    require(CALLERS | {PREFIX, UTF} <= by_name.keys(), 'missing selected Core function')
    starts = {by_name[name][0]: name for name in CALLERS}
    imports, probes = linkage(image)
    full_entries = set(image.starts)
    entries = {}
    region = {}
    for name in sorted(CALLERS):
        pc, data = by_name[name]
        for i, code in enumerate(words(data)):
            q = pc + i*4
            entries[q] = code
            region[q] = (pc, pc+len(data))
    used = set()
    handoffs = {}
    visiting = set()

    @functools.cache
    def cost(p):
        require(p in entries and p not in visiting, f'unknown or cyclic composed PC {p:#x}')
        visiting.add(p)
        w = entries[p]
        kind, kids = successors(p, w, imports, probes, full_entries, None)
        q = kids[0] if kids else None
        callee = None
        if kind == 'call' or (w >> 26 == 5 and not region[p][0] <= q < region[p][1]):
            callee = domains.get(p)
            require(callee and callee['target'] == q, f'missing exact qualified call at {p:#x}')
            handoffs[p] = {**callee, 'transfer': 'BL' if kind == 'call' else 'B'}
        if callee and q in (by_name[PREFIX][0], by_name[UTF][0]):
            n = 142 if q == by_name[PREFIX][0] else UTF_CAP
            used.add(p)
            rest = cost(kids[1]) if kind == 'call' else 0
            result = 1 + n + rest
        elif kind == 'call':
            result = 1 + sum(cost(x) for x in kids)
        else:
            require(kind != 'stop' and p not in probes, 'normal-return proof includes trap/probe')
            result = 1 + max((cost(x) for x in kids), default=0)
        visiting.remove(p)
        credits[p] = result
        return result

    credits = {}
    bounds = {pc: cost(pc) for pc in sorted(starts)}
    rows = [(pc, entries[pc], n, *region[pc]) for pc,n in sorted(credits.items())]
    return starts, bounds, rows, handoffs, used, by_name


def compile_module(folder, name, source, path):
    f = folder / (name + '.lean')
    f.write_text(source)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(str(p) for p in path))
    proc = subprocess.run(['lean','-j1','-DwarningAsError=true','-R',str(folder),'-o',str(f.with_suffix('.olean')),str(f)],
                          cwd=PIN,env=env,capture_output=True,text=True)
    if proc.returncode:
        raise ValueError(proc.stdout + proc.stderr)
    (folder/(name+'-axioms.log')).write_text(proc.stdout)
    require('sorryAx' not in proc.stdout and 'Lean.ofReduceBool' not in proc.stdout, 'unexpected native/sorry axiom')
    subprocess.run(['leanchecker',name], cwd=PIN,env=env,check=True)
    return sha(f.read_bytes())


def get_report(dir_, filename, checksum):
    obj = json.loads((dir_/filename).read_bytes())
    require(obj['image_sha256'] == checksum, f'{filename} checked a different linked candidate')
    return obj


def inventory(image, core, read, fixture):
    result = {row['address']:row for row in read['sites']}
    for row in fixture['sites']:
        require(row['address'] not in result, 'duplicate fixture or public call domain')
        result[row['address']] = row
    by_name = {'::'.join(core['fns'][i]['name'][k] for k in ('module','name')):p for i,(p,_) in image.core_entries(core).items()}
    p = by_name['payload::valid_utf8'] + 24
    result[p] = {'address':p,'caller':'payload::valid_utf8','callee':UTF,'target':by_name[UTF],
                 'theorem':'Norito.Release.Utf8Progress.payloadCallsValidator'}
    return result


def prepare(image, core, out, control, readers, fixtures):
    checksum = sha(image.data)
    read = get_report(readers,'domains.json',checksum)
    fixture = get_report(fixtures,'domains.json',checksum)
    controls = get_report(control,'bounds.json',checksum)
    require(sha((control/'ControlBounds.lean').read_bytes()) == controls['verification_sources']['ControlBounds.lean.inc'],
            'wrong control decoder')
    starts, bounds, rows, calls, used, by_name = graph(image,core,inventory(image,core,read,fixture))
    prefix, utf = by_name[PREFIX][0], by_name[UTF][0]
    normal = set(read_row['address'] for read_row in read['sites'])
    normal.update(p for p,row in calls.items() if row['caller']=='collections::empty_and_multi_element_sequences')
    extras = sorted(used - normal)
    require(len(normal)==19 and len(extras)==2 and all(calls[p]['target']==utf for p in extras), 'unexpected domain inventory')
    source = ['import Acyclic', 'namespace Norito.Release.Acyclic', 'open Norito.Release.Bounds Norito.Native.Flow',
              'set_option maxRecDepth 65536', 'set_option maxHeartbeats 0',
              'def imageEnv : Env := ⟨#['+','.join(map(str,sorted(set(starts)|{prefix,utf})))+'],#[],#[],#[]⟩',
              f'def imageTable : Table := {table_source(rows)}',
              'def siteLimits : List (Nat × Nat × Nat) := [' + ','.join(
                  f'({p},{calls[p]["target"]},{142 if calls[p]["target"]==prefix else UTF_CAP})' for p in sorted(used)) + ']',
              'def lookupLimit (pc dst : Nat) := (siteLimits.find? (fun (p,q,_) => p == pc && q == dst)).map (fun (_,_,n) => n)',
              'theorem ranked : certificate imageEnv lookupLimit imageTable = true := by decide +kernel',
              'def entryBounds : List (Nat × Nat) := [' + ','.join(f'({p},{n})' for p,n in bounds.items()) + ']',
              'theorem entryCosts : entryBounds.all (fun (p,n) => 0 < n && creditAt imageTable p == n) = true := by decide +kernel',
              'def extraUtfSites : List Nat := '+str(extras),
              'def linked := fun p => decodeOp imageEnv lookupLimit p (lookup imageTable p)',
              'def mutationPasses (p word budget : Nat) := let orig := lookup imageTable p; '
              '((decodeOp imageEnv lookupLimit p {orig with code := word}).map (Acyclic.fits (creditAt imageTable) budget)).getD false']
    tail = next(p for p,row in calls.items() if row['caller']=='payload::read_length')
    old = next(w for p,w,*_ in rows if p==tail)
    other = by_name['payload::put_prefix'][0]
    redirected = 0x14000000 | (((other-tail)//4) % 2**26)
    nested = next(p for p,row in calls.items() if row['caller']=='collections::map_entry_boundaries')
    source += [f'theorem changedTail : mutationPasses {tail} {redirected:#x} (creditAt imageTable {tail}) = false := by decide +kernel',
               f'theorem shortBudget : mutationPasses {tail} {old:#x} 142 = false := by decide +kernel',
               f'theorem selfLoop : mutationPasses {nested} 0x14000000 (creditAt imageTable {nested}) = false := by decide +kernel',
               'end Norito.Release.Acyclic']
    compile_module(out,'Acyclic','import ControlBounds\n'+(HERE/'acyclic_progress.lean.inc').read_text(),[out,control])
    compile_module(out,'AcyclicImage','\n'.join(source)+'\n',[out,control])
    return {'starts':starts,'bounds':bounds,'calls':calls,'words':len(rows),'normal':normal,'extras':extras,
            'prefix':prefix,'utf':utf,'mutations':{'changed_tail_target':tail,'underbudget':tail,'self_loop':nested}}


def prefix_control(image, core, out, control):
    """Check get_prefix independently of scalar SAT reflection."""
    out = Path(out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    fid, = [i for i, fn in enumerate(core["fns"])
            if fn["name"] == {"module": "payload", "name": "get_prefix"}]
    base, data = image.core_entries(core)[fid]
    inputs = [encoded([base]), data, (HERE / "acyclic_progress_prefix.lean.inc").read_bytes(),
              image.data, (HERE / "progress_goals/prefix.lean.inc").read_bytes()]
    payload = run_checker("release/progress_goals", ["prefix"], inputs)
    header, source = payload.split(b"\n", 1)
    report = json.loads(header)
    require(report["start"] == base and report["code_sha256"] == sha(data)
            and report["image_sha256"] == sha(image.data) and report["source_sha256"] == sha(source),
            "prefix rank inputs changed")
    digest = compile_module(out, "PrefixControl", source.decode(), [out, Path(control).resolve()])
    require(digest == report["source_sha256"], "prefix rank source changed during replay")
    write_json(out / "prefix-control.json", report)
    return report


def run(image, core, out, control, readers, fixtures, domains, libraries):
    out = Path(out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    control, readers, fixtures, domains = map(lambda p: Path(p).resolve(), (control,readers,fixtures,domains))
    checksum = sha(image.data)
    domain_report = get_report(domains,'acyclic-domains.json',checksum)
    require(sha((domains/'AcyclicDomains.lean').read_bytes()) == domain_report['proof_sha256'], 'wrong callee domain proof')
    result = prepare(image,core,out,control,readers,fixtures)
    paths = list(dict.fromkeys([out,domains,control,readers,fixtures]+[Path(lib).resolve() for lib in libraries]))
    source = 'import AcyclicImage\nimport AcyclicDomains\n' + (HERE/'acyclic_progress_complete.lean.inc').read_text()
    complete = compile_module(out,'AcyclicComplete',source,paths)
    kernel_prefix = out/'prefix'
    prefix = prefix_control(image, core, kernel_prefix, control)
    kernel = compile_module(out,'AcyclicKernel','import AcyclicComplete\nimport PrefixControl\n'+
                            (HERE/'acyclic_progress_kernel.lean.inc').read_text(), [kernel_prefix,*paths])
    report = {'image_sha256':checksum,'core_sha256':sha(json.dumps(core,sort_keys=True).encode()),
              'entries':[{'start':p,'name':name,'instruction_budget':result['bounds'][p]} for p,name in sorted(result['starts'].items())],
              'handoffs':[dict(pc=p,**row) for p,row in sorted(result['calls'].items())],
              'concrete_caller_words':result['words'],'leaf_sites':len(result['normal'])+len(result['extras']),
              'mutations':result['mutations'],'domain_report_sha256':sha((domains/'acyclic-domains.json').read_bytes()),
              'source_sha256':kernel,'scalar_join_sha256':complete,'checked_module':'Norito.Release.Acyclic.allKernelReturns',
              'prefix_control':prefix,'native_register_lemma':'Norito.Release.Acyclic.reachedPrefixMode',
              'arguments':'Typed valid caller-owned memory, private stack and ordinary ARM64/Darwin returns. Caller conditionals can choose either successor. At actual prefix calls the reached W3 transfer implies the scalar mode precondition. The UTF leaf permits every u64 interval. The budget charges every internal call and every native return, with a conservative 19-word allowance for the UTF entry. External memcpy instructions inside Darwin are outside the instruction count.'}
    write_json(out/'acyclic-progress.json',report)
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prefix-only", action="store_true", help="replay only the compact prefix loop")
    for key in ("image", "core", "out", "control"):
        parser.add_argument("--" + key, type=Path, required=True)
    for key in ("readers", "fixtures", "domains"):
        parser.add_argument("--" + key, type=Path)
    parser.add_argument("--library", type=Path, action="append", default=[])
    a = parser.parse_args()
    if a.prefix_only:
        if any((a.readers, a.fixtures, a.domains, a.library)):
            parser.error("--prefix-only takes no caller domains or proof libraries")
        answer = prefix_control(Image(a.image), json.loads(a.core.read_bytes()), a.out, a.control)
        print(answer["abstract_states"], "compact prefix states, bound", answer["bound"])
    else:
        if not all((a.readers, a.fixtures, a.domains)):
            parser.error("composed replay requires --readers, --fixtures and --domains")
        answer = run(Image(a.image), json.loads(a.core.read_bytes()), a.out, a.control,
                     a.readers, a.fixtures, a.domains, a.library)
        print(len(answer["entries"]), "Core return bounds,", len(answer["handoffs"]), "linked handoffs")
