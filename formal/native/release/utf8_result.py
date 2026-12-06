"""Refine native UTF-8 validator returns for every input against the signed package predicates."""
import argparse
import itertools
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from flow import PIN
from macho import Image, require
from norito import digest, sha, write_json
from release.acyclic_progress import compile_module
from release.composition_source import bind_source
from release.header_writer import sat_module
from release.utf8_block_source import run as verify_blocks
from utf8 import Offset, Routine, Scalar, Simd, ShiftedRoutine, add, run as check_image
from utf8_mutations import test as mutations


def intervals(argument, values):
    """Encode adjacent equal finite decoder outcomes without introducing source thresholds."""
    groups = [(key, len(list(group))) for key, group in itertools.groupby(values)]
    boundary = 0
    result = []
    for key, length in groups[:-1]:
        boundary += length
        result.append(f'if {argument} < {boundary} then {key} else ')
    return ''.join(result) + groups[-1][0]


def observed(image, core):
    fid = next(i for i, f in enumerate(core['fns']) if f['name'] == {'module': 'simdutf8', 'name': 'valid_utf8'})
    entry, code = image.core_entries(core)[fid]
    routine = ShiftedRoutine(Routine(entry, code), 8)
    pointer = Offset('input')
    lead = []
    second = []
    continuation = []
    for remaining in range(16):
        row = []
        for b in range(256):
            if not remaining:
                row.append('4')
                continue
            state = Scalar(routine, {1: pointer, 2: remaining}, bytes([b]))
            pc = state.run(0x368, {0x364, 0x418, 0x39c})
            tag = 4
            if pc != 0x418:
                tag = 0 if pc == 0x364 else state.x[9]
                require(state.x[1] == add(pointer, 1) and state.x[2] == remaining-1-tag, 'scalar step cursor')
            row.append(str(tag))
        lead.append(intervals('b', row))
    for b in range(194, 245):
        row = []
        for c in range(256):
            state = Scalar(routine, {1: pointer, 9: 1 + int(b >= 224) + int(b >= 240), 10: b}, bytes([c]))
            pc = state.run(0x39c, {0x418, 0x3f4})
            row.append(str(pc == 0x3f4).lower())
        second.append(intervals('c', row))
    for c in range(256):
        outcomes = []
        for count in (1, 2, 3):
            state = Scalar(routine, {10: pointer, 12: count}, bytes([c]))
            pc = state.run(0x3f4, {0x418, 0x3f4, 0x360})
            outcomes.append(pc != 0x418)
            if pc != 0x418:
                require(state.x[10] == add(pointer, 1) and state.x[12] == count-1 and
                        pc == (0x360 if count == 1 else 0x3f4), 'scalar continuation cursor')
        require(all(x == outcomes[0] for x in outcomes), 'remaining-count dependent byte classification')
        continuation.append(str(outcomes[0]).lower())
    vectors = Simd(ShiftedRoutine(Routine(entry, code), 0x16c), image)
    vectors.run(0xd4,0x104)
    names = ('nativeHi','nativeLo','nativeCur')
    tables = [f'def {name} : List Nat := {list(vectors.v[reg])}' for name,reg in zip(names,(18,19,17))]
    return '\n'.join(['import MakotoPkg.Defs', 'namespace Norito.Release.Utf8Result',*tables,
        'def lead (n b : Nat) : Nat := ' + intervals('n', lead),
        'def second (b c : Nat) : Bool := ' + intervals('(b-194)', second),
        'def cont (c : Nat) : Bool := ' + intervals('c', continuation),
        'end Norito.Release.Utf8Result', ''])


def public_contracts(core):
    found = {}
    for fn in core['fns']:
        name = fn['name']['module'] + '::' + fn['name']['name']
        if name not in ('payload::valid_utf8', 'simdutf8::valid_utf8'):
            continue
        clause = fn['ensures'][-1]
        op, lhs, rhs = clause['prop']['kind']['Binary']
        callee, args = rhs['kind']['Call']
        require(fn['public'] and fn['ret']=='Bool' and clause['origin']=='SpecFile' and op=='Eq'
                and lhs['kind']=='Result' and core['spec_fns'][callee]['name']=={'module':'simdutf8','name':'accepts'}
                and len(args)==3 and [arg['kind'][cast]['kind'] for arg,cast in zip(args,('View','Lift','Lift'))]
                == [{'Local':0},{'Local':1},{'Local':2}], 'wrong signed public UTF-8 result predicate')
        found[name] = len(fn['ensures'])
    require(len(found)==2, 'missing signed public UTF-8 entry')
    return found


def audited(source, module, theorem, reflected):
    check = (HERE.parent/'core_axioms.lean.inc').read_text()
    return ('import Lean\nimport Std.Tactic.BVDecide\n' + source +
            f'\nnamespace {module}.Audit\n' + check +
            f'\nrun_cmd checkCoreAxioms `{theorem} {str(reflected).lower()}\nend {module}.Audit\n')


def run(inputs, stage):
    from release.module_identity import objects, stale_archive_control
    filenames = ('core','artifact','ofuda','definitions','image','source-replay.jsonl')
    files = [Path(__file__),HERE.parent/'utf8.py',HERE.parent/'utf8_mutations.py',HERE/'utf8_block_source.py',
             PIN/'audit/Norito/Utf8Machine.lean',HERE/'utf8_block_source.lean.inc',HERE/'utf8_block_source_words.lean.inc']
    files += [HERE/(name+'.lean.inc') for name in ('utf8_result','utf8_pack','utf8_fullword','utf8_scan_bytes',
              'utf8_scan','utf8_walk_source','utf8_vector_result','utf8_dispatch','utf8_complete')]
    proof_source = {path:sha(path.read_bytes()) for path in files}
    original = {name: (inputs/name).read_bytes() for name in filenames}
    snapshot = stage/'inputs'
    snapshot.mkdir()
    for name,data in original.items():
        (snapshot/name).write_bytes(data)
    image = Image(snapshot/'image')
    core = json.loads(original['core'])
    cert = json.loads(original['ofuda'])
    binding = bind_source(image, original['core'], original['artifact'], original['ofuda'], original['source-replay.jsonl'])
    require(cert['definitions'] == digest('definitions',original['definitions']), 'wrong signed definitions')
    entries = check_image(image,core,release=True)
    public = public_contracts(core)
    postconditions = {name:[v['id'] for v in cert['obligations'] if v['class']=='postcondition' and v['id'].startswith(name+'#')]
                      for name in public}
    require(all(postconditions.values()), 'missing signed UTF-8 source obligations')
    lib = PIN/'.lake/build/lib/lean'
    block = stage/'block'
    machine = block/'audit/Norito/Utf8Machine.lean'
    machine.parent.mkdir(parents=True)
    machine.write_bytes((PIN/'audit/Norito/Utf8Machine.lean').read_bytes())
    subprocess.run(['lake','build','--wfail','Makoto.Utf8Pairs'],cwd=PIN,check=True)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,[block,lib])))
    subprocess.run(['lean','-j1','-DwarningAsError=true','-R',str(block),'-o',str(machine.with_suffix('.olean')),str(machine)],
                   cwd=PIN,env=env,check=True)
    subprocess.run(['leanchecker','audit.Norito.Utf8Machine'],cwd=PIN,env=env,check=True)
    block_report = verify_blocks(snapshot,block)
    require(block_report['source']==binding and block_report['image_sha256']==sha(image.data), 'word proofs differ from image')
    full = stage/'full-word'
    path = [stage,full,block,block/'words',lib]
    modules = {'MakotoPkg.Defs':sha(original['definitions']),'audit.Norito.Utf8Machine':sha(machine.read_bytes())}
    modules['Utf8ScalarRows'] = compile_module(stage,'Utf8ScalarRows',observed(image,core),path)
    def module(name,filename):
        modules[name] = compile_module(stage,name,(HERE/filename).read_text(),path)
    source = (HERE/'utf8_result.lean.inc').read_text()
    modules['Utf8Result'] = compile_module(stage,'Utf8Result',audited(source,'Utf8Result','Norito.Release.Utf8Result.returned',False),path)
    module('Utf8Pack','utf8_pack.lean.inc')
    full_source = audited((HERE/'utf8_fullword.lean.inc').read_text(),'Utf8FullWord','Norito.Release.Utf8Pack.full',True)
    full_report = sat_module(full,'Utf8FullWord',full_source,path)
    modules['Utf8FullWord'] = full_report['source']
    for name,filename in [('Utf8ScanBytes','utf8_scan_bytes'),('Utf8Scan','utf8_scan'),
                          ('Utf8WalkSource','utf8_walk_source'),('Utf8Vector','utf8_vector_result'),
                          ('Utf8Dispatch','utf8_dispatch'),('Utf8Complete','utf8_complete')]:
        module(name,filename+'.lean.inc')
    rejected = mutations(snapshot/'image',snapshot/'core',release=True)
    require(all((inputs/name).read_bytes()==data and (snapshot/name).read_bytes()==data for name,data in original.items()),
            'proof inputs changed')
    require(all(sha(path.read_bytes())==fingerprint for path,fingerprint in proof_source.items()), 'proof source changed during verification')
    compiled=objects(stage,path)
    stale=stale_archive_control(stage,path)
    return dict(compiled_modules=compiled, stale_module_control=stale, image_sha256=sha(image.data), signed=binding, checked_entries=entries, postconditions=postconditions,
                definitions_sha256=sha(original['definitions']), modules=modules, native_mutations_rejected=rejected,
                evidence={'signed_word':'block/utf8-block-source.json','eight_byte_assembly':full_report,
                          'validator_axioms':(stage/'Utf8Complete-axioms.log').read_text().strip()},
                source_mutations=['overlong','maximumScalar'], public_entries=list(public),
                code_sha256={path.name:checksum for path,checksum in proof_source.items()},
                domain='Every addressable immutable byte slice and every unsigned 64-bit start and end, including invalid ranges.',
                theorem='Norito.Release.Utf8Complete.validator', proof_directory=stage.name)


if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('inputs',type=Path)
    parser.add_argument('out',type=Path)
    args=parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    path=Path(tempfile.mkdtemp(dir=args.out.resolve(),prefix='proofs-'))
    result=run(args.inputs.resolve(),path)
    write_json(path/'utf8-result.json',result)
    write_json(args.out/'utf8-result.json',result)
