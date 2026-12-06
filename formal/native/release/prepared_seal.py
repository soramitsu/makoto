"""Compose the signed native start, owned Text write and seal on one output loan."""
import argparse
from copy import deepcopy
import json
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from flow import PIN
from macho import Image, require
from norito import digest, sha, write_json
from release.acyclic_progress import compile_module
from release.composition_source import bind_source
from release.encoder_start_result import prepared_arguments
from release.module_identity import check_archive, objects, stale_archive_control
from release.string_results import archived, replay_assertion


def prepared_match(program):
    """Project the typed entry's complete continuation after encoder::seal."""
    require(prepared_arguments(program) == 'Compact', 'different prepared call sequence')
    entry, = (fn for fn in program['fns'] if fn['name'] == {'module': 'main', 'name': 'encode_prepared'})
    steps = [stmt['kind'] for stmt in entry['body']]
    require(len(steps) == 8, 'different prepared entry continuation')
    usize = {'Int': 'Usize'}
    option = {'Option': usize}
    byte_slice = {'Slice': {'Int': 'U8'}}
    def local_type(i):
        require(type(i) is int and 0 <= i < len(entry['locals']), 'invalid prepared local')
        local = entry['locals'][i]
        require(not local['ghost'], 'ghost prepared local')
        return local['ty']
    out, schema, text, align = [p['local'] for p in entry['params']]
    text_id = local_type(text)['Struct']
    require(program['types'][text_id]['Struct']['name'] == {'module': 'text', 'name': 'Text'} and
            local_type(out) == local_type(schema) == byte_slice and local_type(align) == entry['ret'] == usize,
            'different prepared signature')
    seal = steps[4]['Call']
    result = seal['dst']
    require(program['fns'][seal['callee']['Fn']]['ret'] == local_type(result) == option,
            'wrong seal result destination')
    copy, switch, ret = steps[5]['Let'], steps[6]['Switch'], steps[7]['Return']
    bound = copy['dst']
    require(local_type(bound) == option and result != bound and copy['rv'] == {'Use': {'Copy': result}} and
            switch['scrutinee'] == {'Copy': bound}, 'different prepared seal scrutinee')
    dst = ret['value']['Copy']
    require(local_type(dst) == usize and len(switch['arms']) == 2, 'different prepared scalar return')
    branches = {}
    for arm in switch['arms']:
        pattern = arm['pattern']
        if pattern == 'None':
            name, payload = 'none', None
        else:
            require(isinstance(pattern, dict) and set(pattern) == {'Some'}, 'unknown prepared Option pattern')
            name, payload = 'some used', pattern['Some']
            require(local_type(payload) == usize and payload not in (dst, out, schema, text, align),
                    'wrong prepared Some binding')
        require(name not in branches and len(arm['body']) == 1, 'different prepared match arms')
        assign = arm['body'][0]['kind']['Let']
        require(assign['dst'] == dst, 'prepared return must read both arm destinations')
        val = assign['rv']['Use']
        if 'Copy' in val:
            require(payload is not None and val == {'Copy': payload}, 'different prepared branch operand')
            branches[name] = 'used'
        else:
            literal = val['Const']['Int']
            n = int(literal['value'])
            require(literal['ty'] == 'Usize' and 0 <= n < 2**64, 'different prepared scalar type')
            branches[name] = str(n)
    require(set(branches) == {'some used', 'none'}, 'incomplete prepared Option match')
    some = branches['some used']
    binder = 'used' if some == 'used' else '_'
    return ('def sourceReturn (written : Option W) : W :=\n'
            f'  match written with\n  | some {binder} => {some}\n  | none => {branches["none"]}\n')


def run(public_file, text_file, start_file, seal_file, benchmark_file, program_file, out):
    public, base = archived(public_file)
    text, writer = archived(text_file)
    start, init = archived(start_file)
    seal, end = archived(seal_file)
    prerequisites = [(public_file, public, base), (text_file, text, writer),
                     (start_file, start, init), (seal_file, seal, end)]
    receipt_hashes = {}
    for path, report, archive in prerequisites:
        raw = (archive / path.name).read_bytes()
        require(json.loads(raw) == report and path.read_bytes() == raw, 'changed archived prerequisite receipt')
        receipt_hashes[path] = sha(raw)
    benchmark_bytes = benchmark_file.read_bytes()
    benchmark = json.loads(benchmark_bytes)
    program_bytes = program_file.read_bytes().removesuffix(b'\n')
    program = json.loads(program_bytes)
    program_id = digest('core', program_bytes)
    require(program_id == start['benchmark_core'] == benchmark['benchmark_program']['benchmark_core']
            and start['benchmark_receipt_sha256'] == sha(benchmark_bytes)
            and start['encoder_text_receipt_sha256'] == receipt_hashes[text_file]
            and text['public_receipt_sha256'] == receipt_hashes[public_file], 'different public call prerequisites')
    projection = prepared_match(program)
    inputs = base / 'inputs'
    image = Image(inputs / 'image')
    core = (inputs / 'core').read_bytes()
    source = bind_source(image, core, (inputs / 'artifact').read_bytes(),
                         (inputs / 'ofuda').read_bytes(), (inputs / 'source-replay.jsonl').read_bytes())
    require(source == public['signed'] == text['source'] == start['signed'] == seal['signed']
            and source['core'] == benchmark['benchmark_program']['library_core'], 'different signed library Core')
    require(sha(image.data) == start['image_sha256'] == seal['image_sha256'] == text['image_sha256']
            == public['image_sha256'], 'different linked library')
    checked = json.loads(core)
    entries = image.core_entries(checked)
    symbols = {(fn['name']['module'], fn['name']['name']): entries[i]
               for i, fn in enumerate(checked['fns']) if i in entries}
    for report, key in [(start, 'start'), (text['encoder'], 'write_text'), (seal, 'seal')]:
        require(report['machine_sha256'] == sha(symbols['encoder', key][1]), 'different native encoder::' + key)
    for folder, assertion in [(init / 'bits', start['native_equations']),
                              (end / 'callee', seal['callee_assertion'])]:
        replay_assertion(folder, assertion['cnf'], assertion['lrat'])

    stage = Path(tempfile.mkdtemp(dir=out.resolve(), prefix='proofs-'))
    paths = [stage, init, init / 'bits', end, end / 'callee', writer, writer / 'span',
             base, base / 'full-word', PIN / '.lake/build/lib/lean', base / 'block', base / 'block/words']
    for _, report, archive in prerequisites:
        check_archive(report, archive, paths)
    proof = compile_module(stage, 'PreparedSeal', (HERE / 'prepared_seal.lean.inc').read_text()
                           .replace('SOURCE_RETURN', projection), paths)
    changed = deepcopy(program)
    prepared, = (f for f in changed['fns'] if f['name'] == {'module':'main','name':'encode_prepared'})
    arms = prepared['body'][6]['kind']['Switch']['arms']
    for arm in arms:
        n = '1' if arm['pattern'] == 'None' else '0'
        arm['body'][0]['kind']['Let']['rv'] = {'Use': {'Const': {'Int': {'ty': 'Usize', 'value': n}}}}
    mutant = prepared_match(changed)
    control = compile_module(stage, 'PreparedSealControls', '''import PreparedSeal
namespace Norito.Release.PreparedSeal.Controls
open EncoderSealResult
namespace Changed
CHANGED_RETURN
end Changed
theorem wrongSome : Changed.sourceReturn (some 42) ≠ sourceReturn (some 42) := by decide +kernel
theorem wrongNone : Changed.sourceReturn none ≠ sourceReturn none := by decide +kernel
def reply (p : SpanHeap.W) := callee 4096 256 16 p 1 1 (fun _ => 0) id
theorem staleCursor : (reply 42).size=42 ∧ (reply 40).size=40 ∧ (reply 40).size≠(reply 42).size := by decide +kernel
def heap (p : Nat) : BitVec 8 := if p=4096 then 17 else 0
theorem differentOutputLoan :
    slice (address heap) 4096 1 ≠ SpanHeap.view heap 4097 1 := by decide +kernel
end Norito.Release.PreparedSeal.Controls
'''.replace('CHANGED_RETURN', mutant), paths)
    prepared['body'][4]['kind']['Call']['dst'] = prepared['body'][5]['kind']['Let']['dst']
    try:
        prepared_match(changed)
    except ValueError as exc:
        require('different prepared seal scrutinee' in str(exc), 'unexpected seal destination rejection')
    else:
        raise ValueError('accepted a different seal result destination')
    altered = deepcopy(program)
    prepared, = (f for f in altered['fns'] if f['name'] == {'module':'main','name':'encode_prepared'})
    args = prepared['body'][4]['kind']['Call']['args']
    args[2]['Shared']['local'] = prepared['params'][0]['local']
    try:
        prepared_arguments(altered)
    except ValueError as exc:
        require('wrong prepared arguments for seal' in str(exc), 'unexpected altered call rejection')
    else:
        raise ValueError('accepted the output slice as the seal schema')
    modules = objects(stage, paths)
    for _, report, _ in prerequisites:
        for name in modules.keys() & report['compiled_modules'].keys():
            require(modules[name] == report['compiled_modules'][name], 'changed compiled prerequisite ' + name)
    result = dict(theorem='Norito.Release.PreparedSeal.encodePrepared', library_theorem='Norito.Release.PreparedSeal.encode',
                  proof_directory=stage.name,
                  proof_sha256=proof, control_sha256=control, signed=source, image_sha256=sha(image.data),
                  call_sequence=['encoder::start', 'encoder::write_text', 'encoder::seal'],
                  start_receipt_sha256=receipt_hashes[start_file], seal_receipt_sha256=receipt_hashes[seal_file],
                  benchmark_receipt_sha256=sha(benchmark_bytes), benchmark_program_core=program_id,
                  compiled_modules=modules, stale_module_control=stale_archive_control(stage, paths),
                  controls=['stale writer cursor', 'changed output loan', 'substituted seal schema operand',
                            'changed seal result destination', 'changed Some return', 'changed None return'],
                  scope='The complete typed encode_prepared Core calls three signed library entries on mapped ABI '
                        'loans and returns the seal cursor on success or zero on refusal. The source match consumes '
                        'the native seal Option tag and size. The optimized benchmark entry instructions and physical '
                        'Writer loan are outside this composition. Successful sealing effects are a parameter. '
                        'Imported memory operations are assumed to return.')
    write_json(stage / 'prepared-seal.json', result)
    write_json(out / 'prepared-seal.json', result)
    return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('public', 'text', 'start', 'seal', 'benchmark', 'benchmark_core', 'out'):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    print(run(args.public, args.text, args.start, args.seal, args.benchmark, args.benchmark_core, args.out)['theorem'])
