"""Refine native UTF-8 validator returns for every input against the signed package predicates."""
import argparse
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from core_binding import encoded, run_checker
from flow import linkage, PIN
from macho import Image, require
from norito import digest, sha, write_json
from release.acyclic_progress import compile_module
from release.composition_source import bind_source
from release.header_writer import sat_module
from release.utf8_block_source import run as verify_blocks
from utf8 import (Offset, Routine, Scalar, Simd, ShiftedRoutine, VerificationError,
                  add, check_words as check_private, run as check_image)
from release.controls.replay import check_words


PATHS = HERE/'utf8_paths'


def native_sources():
    return [PATHS/'Kamotsu.toml', *sorted((PATHS/'src').glob('*.mkt'))]


def native(mode, *inputs):
    return run_checker('release/utf8_paths', [mode], inputs)


def observed(image, core):
    """Collect raw registers at cutpoints using the independent ARM64 evaluator."""
    fid = next(i for i, f in enumerate(core['fns']) if f['name'] == {'module': 'simdutf8', 'name': 'valid_utf8'})
    entry, code = image.core_entries(core)[fid]
    vectors = Simd(ShiftedRoutine(Routine(entry, code), 0x16c), image)
    vectors.run(0xd4, 0x104)
    data = bytearray()
    for reg in (18, 19, 17):
        data.extend(vectors.v[reg])
    routine = ShiftedRoutine(Routine(entry, code), 8)
    pointer = Offset('input')
    for start, stops, ptr, initial, outputs in json.loads(native('samples')):
        registers = {ptr: pointer, **dict(initial)}
        for b in range(256):
            state = Scalar(routine, registers, bytes([b]))
            pc = state.run(start, set(stops))
            data.extend(struct.pack('<H', pc))
            # 255 marks an unset or out-of-range register. Only registers
            # live on this return path are consumed by the Makoto checker.
            for reg in outputs:
                value = state.x.get(reg)
                if reg == ptr:
                    data.append(int(value == add(pointer, 1)))
                else:
                    data.append(value if type(value) is int and 0 <= value < 255 else 255)
    return native('rows', data).decode()


def public_contracts(core):
    functions = [{k: fn[k] for k in ('name', 'ret', 'public', 'ensures')}
                 for fn in core['fns'] if fn['name']['name'] == 'valid_utf8'
                 and fn['name']['module'] in ('payload', 'simdutf8')]
    doc = dict(functions=functions, specs=[fn['name'] for fn in core['spec_fns']])
    return json.loads(native('validators', encoded(doc)))


def qualify_words(verified, archive, stage):
    """Replay a private scanner qualification from a completed public archive."""
    sources = [Path(__file__), HERE.parent/'utf8.py', HERE/'utf8_words_result.lean.inc', *native_sources()]
    fingerprints = {path: sha(path.read_bytes()) for path in sources}
    public = json.loads((archive/'utf8-result.json').read_bytes())
    require(public==verified and public['theorem']=='Norito.Release.Utf8Complete.validator', 'wrong public UTF-8 theorem')
    inputs = archive/'inputs'
    image = Image(inputs/'image')
    core_bytes = (inputs/'core').read_bytes()
    core = json.loads(core_bytes)
    require(sha(image.data)==public['image_sha256'] and sha(core_bytes)==public['signed']['checked_core_sha256'],
            'private UTF-8 kernel differs from qualified public image')
    entries = image.core_entries(core)
    ids = {(f['name']['module'],f['name']['name']):i for i,f in enumerate(core['fns'])}
    fid = ids['simdutf8','utf8_words']
    fn = core['fns'][fid]
    addr, body = entries[fid]
    terms = dict(specs=[f['name'] for f in core['spec_fns']], requires=fn['requires'], ensures=fn['ensures'])
    source_edits, controls = json.loads(native('words', encoded(terms), body))
    ref = Routine(*entries[ids['simdutf8','valid_utf8']])
    imports,_ = linkage(image)
    covered = check_private(image,core,entries,ref,imports,True)
    require(covered==public['checked_entries']['simdutf8::utf8_words'], 'private native coverage differs')
    for name, pc, word in controls:
        changed = bytearray(body)
        struct.pack_into('<I', changed, pc, word)
        try:
            check_private(image,core,entries|{fid:(addr,bytes(changed))},ref,imports,True)
        except VerificationError:
            continue
        raise ValueError('accepted private UTF-8 mutation: '+name)
    roots = [stage,archive,archive/'full-word',archive/'block',archive/'block/words',PIN/'.lake/build/lib/lean']
    proof = compile_module(stage,'Utf8WordsResult',(HERE/'utf8_words_result.lean.inc').read_text(),roots)
    require(all(sha(path.read_bytes()) == expected for path, expected in fingerprints.items()),
            'private UTF-8 proof source changed during verification')
    result = dict(theorem='Norito.Release.Utf8WordsResult.returned', proof_sha256=proof,
                  proof_object_sha256=sha((stage/'Utf8WordsResult.olean').read_bytes()),
                  public_receipt_sha256=sha((archive/'utf8-result.json').read_bytes()),public_proof_directory=str(archive),
                  image_sha256=sha(image.data),signed_core_sha256=public['signed']['signed_core_sha256'],
                  entry='simdutf8::utf8_words',entry_address=addr,machine_sha256=sha(body),checked_instructions=covered,
                  domain='start <= end <= length, as required by the signed private function.',
                  rejected_mutations=[label for label,_,_ in controls], rejected_source_mutations=source_edits,
                  code_sha256={str(path.relative_to(HERE.parent)): h for path, h in fingerprints.items()},
                  verifier_sha256=sha(Path(__file__).read_bytes()))
    write_json(stage/'utf8-words-result.json',result)
    return result


def audited(source, module, theorem, reflected):
    check = (HERE.parent/'core_axioms.lean.inc').read_text()
    return ('import Lean\nimport Std.Tactic.BVDecide\n' + source +
            f'\nnamespace {module}.Audit\n' + check +
            f'\nrun_cmd checkCoreAxioms `{theorem} {str(reflected).lower()}\nend {module}.Audit\n')


def run(inputs, stage):
    from core_binding import module_identity_sources, objects, stale_archive_control
    filenames = ('core','artifact','ofuda','definitions','image','source-replay.jsonl')
    files = [Path(__file__),HERE.parent/'utf8.py',HERE/'utf8_block_source.py',
             HERE/'controls/replay.py', HERE/'controls/word_cases.json', HERE/'controls/src/main.mkt',
             HERE/'controls/Kamotsu.toml', HERE/'controls/cases.json',
             PIN/'audit/Norito/Utf8Machine.lean',HERE/'utf8_block_source.lean.inc',HERE/'utf8_block_source_words.lean.inc']
    files += [HERE/(name+'.lean.inc') for name in ('utf8_result','utf8_pack','utf8_fullword','utf8_scan_bytes',
              'utf8_scan','utf8_walk_source','utf8_vector_result','utf8_dispatch','utf8_complete')]
    files.append(HERE.parent/'core_binding.py')
    native_files = [*native_sources(), *module_identity_sources()]
    proof_source = {path:sha(path.read_bytes()) for path in [*files, *native_files]}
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
    rejected = check_words('utf8',image,core,release=True)
    require(all((inputs/name).read_bytes()==data and (snapshot/name).read_bytes()==data for name,data in original.items()),
            'proof inputs changed')
    compiled=objects(stage,path)
    stale=stale_archive_control(stage,path)
    require(all(sha(path.read_bytes())==fingerprint for path,fingerprint in proof_source.items()), 'proof source changed during verification')
    return dict(compiled_modules=compiled, stale_module_control=stale, image_sha256=sha(image.data), signed=binding, checked_entries=entries, postconditions=postconditions,
                definitions_sha256=sha(original['definitions']), modules=modules, native_mutations_rejected=rejected,
                evidence={'signed_word':'block/utf8-block-source.json','eight_byte_assembly':full_report,
                          'validator_axioms':(stage/'Utf8Complete-axioms.log').read_text().strip()},
                source_mutations=['overlong','maximumScalar'], public_entries=list(public),
                code_sha256={str(path.relative_to(HERE)) if path in native_files else path.name: checksum
                             for path, checksum in proof_source.items()},
                domain='Every addressable immutable byte slice and every unsigned 64-bit start and end, including invalid ranges.',
                theorem='Norito.Release.Utf8Complete.validator', proof_directory=stage.name)


if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--words', action='store_true', help='check the private scanner against a public proof directory')
    parser.add_argument('inputs',type=Path)
    parser.add_argument('out',type=Path)
    args=parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    path=Path(tempfile.mkdtemp(dir=args.out.resolve(),prefix='proofs-'))
    if args.words:
        receipt = json.loads((args.inputs/'utf8-result.json').read_bytes())
        archive = (args.inputs/receipt['proof_directory']).resolve()
        result = qualify_words(receipt, archive, path)
        write_json(args.out/'utf8-words-result.json', result | {'proof_directory': path.name})
        sys.exit(0)
    result=run(args.inputs.resolve(),path)
    write_json(path/'utf8-result.json',result)
    write_json(args.out/'utf8-result.json',result)
