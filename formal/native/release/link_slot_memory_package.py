"""Replay saved-return-slot memory proofs on the complete linked Norito dylib and record uncovered stores."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from literal_io import formatter_cache
from macho import Image, require
from norito import digest, sha, write_json
from release.normal_effects import proof_directory
from release import (link_slot_memory, link_slot_memory_aliases, link_slot_memory_arguments,
                     link_slot_memory_calls, link_slot_memory_copies, link_slot_memory_header,
                     link_slot_memory_header_result, link_slot_memory_loans, link_slot_memory_tags,
                     link_slot_memory_prefixes, link_slot_memory_frame, link_slot_memory_literal, crc64_memory,
                     link_slot_memory_arrays, link_slot_memory_scalars, link_slot_memory_sha, physical_call_loans)


def guard_archive(guards, image):
    if (guards/'bodies/package-guards.json').is_file():
        return guards
    manifest = guards/'guards.json'
    report = json.loads(manifest.read_bytes())
    require(report['image_sha256'] == sha(image.data), 'guard archive belongs to another library')
    return proof_directory(manifest, report)


def release_binding(reportfile, image, canonical):
    """Bind the footprint inventory to the reproduced library and certified Core."""
    raw = reportfile.read_bytes()
    record = json.loads(raw)
    archive = proof_directory(reportfile, record)
    meta = record['build']
    source = archive/'source'
    require(meta == json.loads((archive/'build/build.json').read_bytes()), 'changed release build receipt')
    require(image.data == (archive/'build/library.dylib').read_bytes() and
            record['native_a2']['image_sha256'] == meta['image_sha256'] == sha(image.data), 'release image differs')
    require((source/'norito.core').read_bytes() == canonical and
            meta['canonical_core'] == digest('core',canonical), 'release source differs')
    cert = (source/'norito.ofuda').read_bytes()
    summary = json.loads(cert)['summary']
    require(record['all_core_entries_checked'] and
            record['native_a2']['source_certificate'] == meta['source_certificate'] == digest('ofuda',cert) and
            record['source_obligations'] == summary and summary['open'] == summary['assumed'] == 0 and
            summary['total'] == summary['proved'], 'incomplete or different release source certificate')
    return dict(release_report_sha256=sha(raw),image_sha256=meta['image_sha256'],
                source_certificate=meta['source_certificate'],canonical_core=meta['canonical_core'],
                source_obligations=summary)


def summarize(image, corepath, guards, out, *, release=None, progress=None):
    core_raw = corepath.read_bytes()
    image_sum, core_sum = sha(image.data), sha(core_raw)
    # emit-core prints one LF after the exact, independently rebuilt package artifact.
    package_bytes = core_raw[:-1] if core_raw.endswith(b'\n') else core_raw
    require(not package_bytes.endswith(b'\n'), 'ambiguous package Core final newline')
    core_forms = (sha(package_bytes), sha(package_bytes + b'\n'))
    reports = {}
    receipts = {}
    paths = dict(direct='direct-qualified/link-slot-memory.json', loans='loans/link-slot-loans.json',
                 arguments='arguments-complete/link-slot-arguments.json', calls='calls-complete/link-slot-call-loans.json',
                 joint_calls='calls-complete/joint/call-footprints.json',
                 choices='aliases-complete/link-slot-aliases.json', copies='copies/link-slot-copies.json',
                 header='header/link-slot-header.json', result='header-result-complete/link-slot-header-result.json',
                 tags='tags/link-slot-tags.json', prefixes='prefixes/link-slot-prefixes.json',
                 frame='frame-writer/link-slot-frame-writer.json', literal='literal/link-slot-literal.json',
                 crc='crc-copy/link-slot-crc-copy.json', crc_result='crc-copy/crc64-copy-result.json', arrays='arrays/link-slot-arrays.json',
                 scalar='scalar-writers/link-slot-scalars.json', scalar_physical='scalar-writers/physical-scalar-stores.json', sha='compressor-physical/link-slot-sha.json')
    for name, relative in paths.items():
        raw = (out/relative).read_bytes()
        record = json.loads(raw)
        require(record['image_sha256'] == image_sum, f'{name} uses a different linked image')
        require(record.get('core_sha256', core_sum) in core_forms, f'{name} uses another source package')
        receipts[relative], reports[name] = sha(raw), record
    joint = reports['joint_calls']
    call_dir = (out/paths['joint_calls']).parent
    require(joint['source_receipt_sha256'] == receipts[paths['calls']] and
            joint['proof_sha256'] == sha((call_dir/'AllCallLoans.lean').read_bytes()) and
            joint['model_sha256'] == sha((call_dir/'SlotCallJoint.lean').read_bytes()) and
            joint['call_sites'] == reports['calls']['call_sites'] and
            joint['arguments'] == reports['calls']['checked_arguments'],
            'different joint call argument certificate')
    args_dir = (out/paths['arguments']).parent
    physical = reports['arguments']['physical_stores']
    require(physical['proof_sha256'] == sha((args_dir/'ArgumentPhysicalStores.lean').read_bytes()) and
            physical['store_model_sha256'] == sha((args_dir/'SlotArgumentStore.lean').read_bytes()) and
            physical['byte_model_sha256'] == sha((args_dir/'StoreEffects.lean').read_bytes()),
            'changed physical argument store proof')
    compressors = (out/paths['sha']).parent
    for mod, expected in reports['sha']['models'].items():
        require(sha((compressors/(mod+'.lean')).read_bytes()) == expected, 'changed SHA proof model '+mod)
    for name, row in reports['sha']['entries'].items():
        mod, prop = row['theorem'].split('.')
        require(prop == 'preservesSpill' and sha((compressors/(mod+'.lean')).read_bytes()) == row['source_sha256'],
                'changed compressor store proof for '+name)
        proof = (compressors/(mod+'.lean')).read_text()
        imports = {line.removeprefix('import ') for line in proof.splitlines() if line.startswith('import ')}
        parts = {key:val for key,val in reports['sha']['models'].items() if key.startswith(mod+'Part')}
        base = mod+'Base'
        require(parts and imports == parts.keys() and
                row['checkpoint_modules'] == parts | {base:reports['sha']['models'][base]},
                'incomplete compressor checkpoint evidence for '+name)
    writers = (out/paths['scalar']).parent
    physical_scalars = reports['scalar_physical']
    require(physical_scalars['source_receipt_sha256'] == receipts[paths['scalar']] and
            physical_scalars['proofs'].keys() == reports['scalar']['entries'].keys(),
            'different physical scalar store inputs')
    for name, row in reports['scalar']['entries'].items():
        directory = writers/name.replace('::','-')
        proof, = directory.glob('SlotScalar*Proof.lean')
        joined, = directory.glob('SlotScalar*Spill.lean')
        native, = directory.glob('SlotScalar*Native.lean')
        require(sha(native.read_bytes()) == physical_scalars['proofs'][name], 'changed native scalar store proof')
        require(sha(proof.read_bytes()) == row['source_sha256'] and
                sha(joined.read_bytes()) == row['saved_bytes_sha256'] and
                sha((directory/'refutation.lrat').read_bytes()) == row['lrat_sha256'],
                'changed scalar store proof for '+name)
    crc = reports['crc_result']
    require(crc['symbol'] == '_mk_crc64_xz_copy' and crc['function_words']*4 ==
            len(image._function_bytes(image.address(crc['symbol']))), 'wrong hardware CRC routine')
    stack = reports['direct']
    require(stack['package_proof_sha256'] == sha((out/'direct-qualified/AllLinkedStackWords.lean').read_bytes()),
            'direct store package certificate changed')
    guard_data = json.loads((guards/'bodies/package-guards.json').read_bytes())
    require(guard_data['image_sha256'] == image_sum and
            guard_data['source_sha256'] == reports['loans']['guard_module_sha256'], 'guard body changed')
    raw_stores = {p for row in stack['routines'] for p in row['indirect_store_pcs']}
    require(len(raw_stores) == stack['store_kinds']['indirect'] and
            stack['instructions'] == sum(stack['store_kinds'].values()), 'incomplete physical store inventory')
    guard_stores = {p for g in guard_data['entries'] for p in raw_stores if g['save'] < p < g['check']}
    # Each group has its stated source-valid domain and writable-loan assumptions.
    # Preserve intersections so that a store covered twice is counted once.
    coverage = dict(
        typed_argument_or_private_stack={s['pc'] for row in reports['arguments']['routines'] for s in row['writes']},
        alternate_private_stack=set(reports['choices']['additional_store_pcs']),
        guarded_body=guard_stores, frame_header=set(reports['header']['indirect_store_pcs']),
        header_result=set(reports['result']['indirect_store_pcs']),
        copy_and_text={pc for row in reports['copies']['entries'].values() for pc in row['indirect_store_pcs']},
        indexed_tags={pc for row in reports['tags']['entries'] for pc in row['store_pcs']},
        field_and_span={pc for row in reports['prefixes']['entries'].values() for pc in row['indirect_store_pcs']},
        frame_writer=set(reports['frame']['indirect_store_pcs']),
        literal_formatter=set(reports['literal']['indirect_store_pcs']),
        crc_copy=set(reports['crc']['indirect_store_pcs']),
        array_windows={p for row in reports['arrays']['entries'].values() for p in row['indirect_store_pcs']},
        scalar_windows={p for row in reports['scalar']['entries'].values()
                        for p in row['store_pcs'] + row['excluded_stores']},
        sha_windows={p for row in reports['sha']['entries'].values() for p in row['indirect_store_pcs']})
    covered = set.union(*coverage.values())
    require(covered <= raw_stores, 'footprint theorem names a non-indirect-store PC')
    core = json.loads(core_raw)
    names = {start:'::'.join(core['fns'][index]['name'][k] for k in ('module','name'))
             for index,(start,_) in image.core_entries(core).items()}
    cache = formatter_cache(core)
    names[image.address(cache)] = cache
    per_routine = []
    for row in stack['routines']:
        sites = set(row['indirect_store_pcs'])
        if sites:
            per_routine.append(dict(start=row['start'], name=names.get(row['start'],f"private_{row['start']}"),
                                    saves_lr=row['owns_saved_lr'], indirect_stores=len(sites),
                                    remaining=sorted(sites-covered)))
    for group in ('arrays','scalar','sha'):
        for name, row in reports[group]['entries'].items():
            start = row['start']
            require(names.get(start) == name and sha(image._function_bytes(start)) == row['machine_sha256'],
                    f'{group} source entry or bytes changed for {name}')
    unknown = raw_stores-covered
    owners = {pc for row in per_routine if row['saves_lr'] for pc in row['remaining']}
    summary = dict(
        image_sha256=image_sum, core_sha256=core_sum, canonical_core_sha256=core_forms[0],
        emit_core_sha256=core_forms[1], entries=stack['entries'], instructions=stack['instructions'],
        store_word_counts=stack['store_kinds'], abi_loan_arguments=reports['calls']['checked_arguments'],
        abi_loan_call_sites=reports['calls']['call_sites'], unverified_fixed_abi_arguments=reports['calls']['unverified_fixed_arguments'],
        calls_with_multiple_fixed_loans=joint['calls_with_multiple_loans'],
        indirect_store_pcs_covered=len(covered), indirect_store_pcs_open=len(unknown),
        open_in_routines_saving_lr=len(owners),
        scope='Normal Darwin arm64 execution, valid nonwrapping input and writable loans, callee and runtime effects as recorded by each theorem.',
        qualification='Saved link-register slot byte preservation on the recorded physical store and callee domains.',
        group_static_store_pcs={k:len(v) for k,v in coverage.items()}, routines=per_routine,
        receipt_sha256=receipts)
    if release is not None:
        summary['verified_release'] = release_binding(release, image, package_bytes)
    if progress is not None:
        linked = physical_call_loans.run(out, progress, guards)
        require(linked['image_sha256'] == image_sum and linked['core_sha256'] in core_forms,
                'physical call windows refer to another image or Core')
        summary['physical_call_windows'] = linked
    write_json(out/'link-slot-isolation.json',summary)
    return summary


def run(imagefile, corefile, guards, out, *, release=None, progress=None):
    image = Image(imagefile)
    out, guards = out.resolve(), guard_archive(guards.resolve(), image)
    out.mkdir(parents=True, exist_ok=True)
    direct, arguments = out/'direct-qualified', out/'arguments-complete'

    def registers():
        link_slot_memory.run(image, direct)
        crc64_memory.run(imagefile, direct, out/'crc-copy')
        link_slot_memory_sha.certify(image, corefile, direct, out/'compressor-physical')
        link_slot_memory_tags.run(image, corefile, direct, out/'tags')
        link_slot_memory_prefixes.run(image, corefile, direct, out/'prefixes')
        link_slot_memory_arguments.run(image, corefile, direct, arguments)
        link_slot_memory_calls.run(image, corefile, direct, arguments, out/'calls-complete')
        link_slot_memory_aliases.run(image, direct, arguments, out/'aliases-complete')

    def symbolic():
        link_slot_memory_header.run(image, corefile, out/'header')
        link_slot_memory_header_result.run(image, corefile, out/'header-result-complete')
        link_slot_memory_copies.run(image, corefile, out/'copies')
        link_slot_memory_frame.run(image, corefile, out/'frame-writer')
        link_slot_memory_literal.run(image, corefile, out/'literal')
        link_slot_memory_arrays.run(image, corefile, out/'arrays')
        link_slot_memory_scalars.run(image, corefile, out/'scalar-writers')

    with ThreadPoolExecutor(max_workers=3) as pool:
        tasks = [pool.submit(registers), pool.submit(symbolic),
                 pool.submit(link_slot_memory_loans.run, image, guards, out/'loans')]
        for job in tasks:
            job.result()
    link_slot_memory_scalars.physical_entries(image, json.loads(corefile.read_bytes()), out/'scalar-writers', direct)
    return summarize(image, corefile, guards, out, release=release, progress=progress)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ('image', 'core', 'guards', 'out'):
        parser.add_argument(arg, type=Path)
    parser.add_argument('--release', type=Path, help='bind the inventory to a completed native release.json and its artifacts')
    parser.add_argument('--progress', type=Path, help='join fixed call footprints to the matching physical return proof directory')
    parser.add_argument('--require-complete', action='store_true',
                        help='require coverage for every indirect store and fixed internal ABI loan')
    args = parser.parse_args()
    result = run(args.image, args.core, args.guards, args.out, release=args.release, progress=args.progress)
    if args.require_complete:
        require(result['indirect_store_pcs_open'] == 0 and not result['unverified_fixed_abi_arguments'],
                'saved return slot proof has uncovered stores or ABI loans')
    print(result['entries'],result['indirect_store_pcs_covered'],result['indirect_store_pcs_open'],
          result['open_in_routines_saving_lr'])
