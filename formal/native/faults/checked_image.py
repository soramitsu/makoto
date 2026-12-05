"""Rebuild the loadable checked library and join its loader identity to every diagnostic selection."""
import argparse
from pathlib import Path
import json
import re
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from faults import verify
from flow import PIN, words
from macho import Image, require
from norito import build, sha, write_json
from release.acyclic_progress import compile_module
from release.composition_source import bind_source
from release.loadable_image import run as compare_loader
from release.module_identity import closure
from release.string_results import archived


def file_hash(path):
    return sha(path.read_bytes())


def check_statuses(image, report, proof, stage):
    """Re-decode each actual wrong-status instruction against the certified original render result."""
    positive = (proof/'Candidate.lean').read_text()
    require(sha(positive.encode()) == report['generated_proof_sha256'], 'changed selection proof')
    lines = ['import Diagnostics','open Norito.Native.Diagnostics']
    changes = []
    for block in report['blocks']:
        pc, status = block['address'], block['status']
        start = image.text.offset+pc-image.text.addr
        instruction = 0x52800000 | status<<5
        require(int.from_bytes(image.read(pc+32,4),'little') == instruction and status in verify.STATUS.values(),
                'different status move or source status')
        # Check the public block theorem actually belongs to the measured original words.
        match = re.search(rf'^theorem block{pc} : decode {pc} (\[.+?\]) = some (⟨.+?⟩) := by decide \+kernel$',positive,re.M)
        original = words(image.read(pc,40))
        require(match is not None and json.loads(match[1]) == original,'different decoder window')
        expected = match[2]
        changed_status = 101+(status-100)%len(verify.STATUS)
        data = bytearray(image.data)
        struct.pack_into('<I',data,start+32,0x52800000 | changed_status<<5)
        mutant = words(data[start:start+40])
        require(original[:8] == mutant[:8] and original[9:] == mutant[9:] and original[8] != mutant[8],
                'wrong status control offset')
        lines.extend([f'theorem initial{pc} : decode {pc} {original} = some {expected} := by decide +kernel',
                      f'theorem refused{pc} : decode {pc} {mutant} ≠ some {expected} := by decide +kernel',
                      f'theorem changed{pc} : (decode {pc} {mutant}).map Render.status = some {changed_status} := by decide +kernel'])
        changes.append(dict(pc=pc,source=block['site'],status=status,changed_status=changed_status,changed_image_sha256=sha(data)))
    require(len({r['changed_image_sha256'] for r in changes}) == len(changes) == 103, 'missing independent status control')
    compile_module(stage,'CheckedStatus','\n'.join(lines)+'\n',[stage,proof])
    return changes


def physical_faults(image, core, report):
    """Call both signed rotate entries through the loaded public table in isolated processes."""
    invoke = """import ctypes,sys
p, fid, width, count, n = sys.argv[1:]
t = ctypes.c_uint64 if int(width)==64 else ctypes.c_uint32
lib = ctypes.CDLL(p)
entries = (ctypes.c_void_p * int(n)).in_dll(lib,'makoto_core_entries')
fn = ctypes.CFUNCTYPE(t,t,ctypes.c_uint32)(entries[int(fid)])
print(fn((1<<(int(width)-1))+1,int(count)))
"""
    rows, tests = {b['site']:b for b in report['blocks']}, []
    for i,fn in enumerate(core['fns']):
        name = fn['name']['module']+'::'+fn['name']['name']
        if name not in report['fault_selection_all_u32_counts']:
            continue
        width,(high,zero) = verify.rotate_sites(fn)
        for count,site in [(1,None),(width,high),(0,zero)]:
            result = subprocess.run([sys.executable,'-I','-c',invoke,str(image),str(i),str(width),str(count),str(len(core['fns']))],
                                    capture_output=True)
            if site is not None:
                expected = rows[site]
                require(result.returncode == expected['status'] and result.stderr == (expected['message']+'\n').encode()
                        and not result.stdout, 'different physical diagnostic for '+site)
            else:
                require(result.returncode == 0 and not result.stderr and result.stdout ==
                        (str((1<<(width-1))+(1<<(width-2)))+'\n').encode(), 'incorrect physical successful rotate')
            tests.append(dict(function=name,count=count,site=site,status=result.returncode,stderr=result.stderr.decode()))
    require(len(tests)==6,'missing checked ABI control')
    return tests


def run(args):
    baseline_file = args.baseline/'library.dylib'
    candidate_file = args.candidate/'library.dylib'
    old, old_proof = archived(args.reference_faults)
    old_build = json.loads((args.baseline/'build.json').read_bytes())
    current_build = json.loads((args.candidate/'build.json').read_bytes())
    require(file_hash(args.reference_faults) == args.reference_faults_sha256 and
            old['image_sha256'] == old_build['image_sha256'] == file_hash(baseline_file) and
            old['source_certificate'] == old_build['source_certificate'], 'different diagnostic baseline')
    inputs = args.inputs
    candidate = Image(candidate_file)
    core_bytes = (inputs/'core').read_bytes()
    core = json.loads(core_bytes)
    signed = bind_source(candidate,core_bytes,*(inputs.joinpath(p).read_bytes() for p in ('artifact','ofuda','source-replay.jsonl')))
    require(signed['ofuda'] == current_build['source_certificate'] and
            signed['core'] == old['core'] == current_build['canonical_core'] == old_build['canonical_core'] and
            sha(candidate.data) == current_build['image_sha256'] and
            all(old_build[k] == current_build[k] for k in ('generated_c_sha256','entries','functions','emitter_source_obligations')),
            'checked image, emitted C or signed Core identity differs')
    args.out.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryDirectory(dir=args.out,prefix='.checking-') as tmp:
        stage = Path(tmp)/'checked'
        stage.mkdir()
        _, rebuilt = build(stage/'rebuild',args.compiler,inputs/'ofuda',inputs/'artifact',package=args.package,release=False)
        require(rebuilt == current_build and (stage/'rebuild/library.dylib').read_bytes() == candidate.data and
                (stage/'rebuild/library.core.json').read_bytes() == core_bytes, 'checked rebuild differs')
        comparison = compare_loader(baseline_file,candidate_file,args.reference_faults,args.reference_faults_sha256,stage/'loader.json')
        if args.faults:
            current,proof = archived(args.faults)
        else:
            proof = stage/'faults'
            current = verify.proof(candidate_file,inputs/'core',inputs/'ofuda',proof)
            write_json(proof/'diagnostics.json',current)
        require(current['image_sha256'] == comparison['image_sha256'] and current['source_certificate'] == signed['ofuda'],
                'fault replay identifies different bytes or certificate')
        drop = {'image_sha256','source_certificate','proof_directory'}
        require({k:v for k,v in old.items() if k not in drop} == {k:v for k,v in current.items() if k not in drop},
                'changed source-to-fault correspondence')
        require(current['guard_correspondence_scope'] ==
                {'from_entry_or_entry_prefix':103,'at_other_typed_operand_states_only':0,'at_UTF_loop_head':0} and
                current['distinct_faults'] == current['source_sites_with_guard_correspondence'] == 83 and
                not current['diagnostics_without_guard_correspondence'],'incomplete checked program coverage')
        modules = closure([proof/'Candidate.olean'],[proof],artifact_roots=[proof])
        require(modules == closure([old_proof/'Candidate.olean'],[old_proof],artifact_roots=[old_proof]),
                'substituted diagnostic source or proof object')
        for filename, digest in current['guard_rule_sha256'].items():
            path = HERE/filename if (HERE/filename).exists() else HERE.parent/filename
            require(file_hash(path)==digest,'changed checked source projection '+filename)
        for name,record in modules.items():
            if name != 'Candidate':
                require(record['source_sha256'] == file_hash(HERE/(name+'.lean')),'different kernel model '+name)
        statuses = check_statuses(candidate,current,proof,stage)
        observed = physical_faults(candidate_file,core,current)
        archive = Path(tempfile.mkdtemp(dir=args.out,prefix='proofs-'))
        stage.replace(archive)
        receipt = dict(proof_directory=archive.name, mode='checked', image_sha256=sha(candidate.data),
                       baseline_image_sha256=old['image_sha256'],source=signed, baseline_ofuda=old['source_certificate'],
                       baseline_faults_sha256=file_hash(args.reference_faults),baseline_build_sha256=file_hash(args.baseline/'build.json'),
                       candidate_build_sha256=file_hash(args.candidate/'build.json'),rebuilt_image_sha256=rebuilt['image_sha256'],
                       compiler_sha256=rebuilt['compiler_sha256'],generated_c_sha256=rebuilt['generated_c_sha256'],
                       diagnostics_sha256=file_hash(args.faults or archive/'faults/diagnostics.json'),
                       loader_receipt_sha256=file_hash(archive/'loader.json'),uuid=comparison['uuid'],
                       instruction_and_stub_bytes=comparison['identical_instruction_and_stub_bytes'],
                       loader_mutations=comparison['mutation_controls'],compiled_modules=modules,
                       blocks=current['write_exit_pairs'],obligations=current['distinct_faults'],scope=current['guard_correspondence_scope'],
                       finite_traces=current['finite_traces'],status_mutations=statuses,status_object_sha256=file_hash(archive/'CheckedStatus.olean'),
                       status_source_sha256=file_hash(archive/'CheckedStatus.lean'),physical_rotate_cases=observed,
                       driver_sha256=file_hash(Path(__file__)),
                       domain='Each diagnostic guard is derived from entry or a checked entry prefix with its documented ABI hypotheses. '
                              'Darwin fwrite and exit supply external effects. This receipt covers diagnostic selection and rendering '
                              'on the checked image. Optimized-library Saniwa evidence is separately image-scoped.')
        write_json(archive/'checked-image.json',receipt)
        write_json(args.out/'checked-image.json',receipt)
    return receipt


if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ('baseline','candidate','reference-faults','inputs','package','compiler','out'):
        parser.add_argument('--'+name,required=True,type=lambda s:Path(s).resolve())
    parser.add_argument('--reference-faults-sha256',required=True)
    parser.add_argument('--faults',type=lambda s:Path(s).resolve(),help='consume a separately replayed full proof for this exact checked image')
    result = run(parser.parse_args())
    print(f"Verified {result['blocks']} diagnostic blocks with {len(result['status_mutations'])} distinct wrong-status controls.")
