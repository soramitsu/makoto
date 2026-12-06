"""Verify the signed prepared Text encoder with its linked, physically executed CRC64 helper."""
import argparse
import json
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from flow import PIN, words
from macho import Image, require
from norito import sha, write_json
from release import crc_read_entry, crc_read_schedule, crc_read_suffix, crc_read_wide
from release.acyclic_progress import compile_module
from release.frame_success_imports import validated_imports
from release.module_identity import assert_objects, closure, stale_archive_control
from release.prepared_assign import checked_generation
from release.prepared_crc_call import native_registers
from release.prepared_frame import merge_imports
from release.string_results import archived


def run(args):
    prepared, prepared_root = archived(args.prepared)
    assignment, assign_root = archived(args.assignment)
    caller, caller_root = archived(args.caller)
    entry, entry_root = archived(args.entry)
    lane, lane_root = archived(args.lane)
    wide, wide_root = archived(args.wide)
    suffix, suffix_root = archived(args.suffix)
    frame, frame_root = validated_imports(args.frame)
    reference_file = args.inputs/'image'
    image = Image(reference_file)
    core_bytes = (args.inputs/'core').read_bytes()
    require(all(r['image_sha256'] == sha(image.data) for r in (caller,prepared,assignment,entry,lane,wide,suffix,frame))
            and sha(core_bytes) == caller['signed']['checked_core_sha256'], 'mismatched native image or canonical Core')
    require(caller['prepared_receipt_sha256'] == assignment['prepared_receipt_sha256'] == sha(args.prepared.read_bytes())
            and entry['lane_receipt_sha256'] == wide['tail_receipt_sha256'] == suffix['lane_receipt_sha256'] == sha(args.lane.read_bytes())
            and suffix['entry_receipt_sha256'] == sha(args.entry.read_bytes())
            and all(r['frame_receipt_sha256'] == sha(args.frame.read_bytes()) for r in (caller,prepared,entry,lane,wide,suffix))
            and assignment['frame_imports_sha256'] == sha(args.frame.read_bytes()), 'different prerequisite proofs')
    support = PIN/'.lake/build/lib/lean'
    caller_paths = [caller_root,prepared_root,prepared_root/'imports',support]
    assign_paths = [assign_root,assign_root/'imports',support]
    suffix_paths = [suffix_root,entry_root,lane_root,frame_root,support]
    wide_paths = [wide_root,frame_root,support]
    generations = []
    for report, root, paths, endpoints in (
        (caller,caller_root,caller_paths,['PreparedCrcCall']),
        (assignment,assign_root,assign_paths,['PreparedAssign','PreparedAssignControls']),
        (suffix,suffix_root,suffix_paths,['CrcReadSuffix']),
        (wide,wide_root,wide_paths,['CrcWideResult']),
    ):
        generations.append((checked_generation(report,root,paths,endpoints),paths))

    args.out.mkdir(parents=True,exist_ok=True)
    stage = Path(tempfile.mkdtemp(prefix='proofs-',dir=args.out.resolve()))
    packaging = None
    if args.loadable_image is not None:
        from release.loadable_image import run as compare_images

        # The historical imports are checked above against the reference library.
        # Compare every program byte, address and relocation before lifting from the
        # packaged library. Its new image digest cannot authenticate old A2 objects.
        packaging = compare_images(reference_file, args.loadable_image, args.caller,
                                   sha(args.caller.read_bytes()), stage/'loadable-image.json')
        image = Image(args.loadable_image)
        require(sha(image.data) == packaging['image_sha256'] and
                caller['image_sha256'] == packaging['reference_image_sha256'],
                'library changed after the loader comparison')
    registers, routes, observed = native_registers(image,json.loads(core_bytes))
    addr, data = image.symbol('_mk_crc64_xz_copy')
    require(observed == caller['call'] and observed['target'] == addr and
            all(report['helper_sha256'] == sha(data) for report in (entry,lane,wide,suffix)),
            'different caller registers or linked helper')
    scalar, _ = crc_read_entry.extract(image,words(data))
    projections = {
        caller_root/'PreparedCrcCall.lean': (HERE/'prepared_crc_call.lean.inc').read_text()
            .replace('REGISTER_PROJECTION',registers).replace('ROUTE_PROJECTION',routes),
        entry_root/'CrcReadEntry.lean': (HERE/'crc_read_entry.lean.inc').read_text().replace('GENERATED_REGISTERS',scalar),
        suffix_root/'CrcReadSuffix.lean': crc_read_suffix.module(image),
        wide_root/'CrcReadSchedule.lean': crc_read_schedule.module(words(data)),
        wide_root/'CrcReadLaneTail.lean': (HERE/'crc_read_lane_tail.lean.inc').read_text(),
        assign_root/'PreparedAssign.lean': (HERE/'prepared_assign.lean.inc').read_text(),
    }
    for name, stem in crc_read_wide.SOURCES:
        projections[wide_root/(name+'.lean')] = (HERE/(stem+'.lean.inc')).read_text()
    require(all(path.read_text() == source for path,source in projections.items()),
            'source or instruction projection differs from the checked import')

    imports = stage/'imports'
    bound = merge_imports(imports,generations)
    paths = [stage,imports,support]
    validated_imports(args.frame,paths=paths)
    modules = {
        'PreparedCrcReturn':'prepared_crc_return', 'CrcReadObservations':'crc_read_observations',
        'CrcFullRead':'crc_full_read', 'PreparedCrcMachine':'prepared_crc_machine',
    }
    for name, stem in modules.items():
        source = (HERE/(stem+'.lean.inc')).read_text()
        if name == 'PreparedCrcMachine':
            source = source.replace('CALL_WORD',str(observed['bl'])).replace('CALL_SITE',str(observed['pc'])).replace('CALL_TARGET',str(addr))
        compile_module(stage,name,source,paths)
    compiled = closure([stage/'PreparedCrcMachine.olean'],paths,artifact_roots=paths)
    used = {k:v for k,v in compiled.items() if k not in modules}
    assert_objects({k:bound[k] for k in used},used)
    require({'PreparedCrcCall','CrcReadEntry','CrcWideResult','CrcReadSuffix','PreparedAssign','PreparedFrame'}.issubset(used),
            'missing native execution or input binding')
    result = dict(theorem='Norito.Release.PreparedCrcMachine.encode',
                  guarded_input='Norito.Release.PreparedCrcMachine.fromInput',
                  guarded_status='Norito.Release.PreparedCrcMachine.exactStatus',
                  assigned='Norito.Release.PreparedCrcMachine.assigned', helper='Norito.Release.CrcFullRead.fromCall',
                  every_return='Norito.Release.CrcFullRead.refines', proof_directory=stage.name,
                  image_sha256=sha(image.data), helper_sha256=sha(data), crc_table_sha256=suffix['crc_table_sha256'],
                  signed=caller['signed'], call=observed, physical_text_bytes=[0,65535],
                  receipts={key:sha(getattr(args,key).read_bytes()) for key in
                            ('prepared','assignment','caller','entry','lane','wide','suffix','frame')},
                  compiled_modules=compiled, changed_object_control=stale_archive_control(stage,paths),
                  domain='Mapped, nonwrapping, disjoint output, Text and schema loans and private stack. '
                         'On every admitted input, an actual CRC read execution exists and every modeled return '
                         'gives the complete frame. Every rejected request preserves the caller heap. The assignment '
                         'and guarded-input theorems also use valid descriptor and mutable Text loans and returning Darwin memcpy.')
    if packaging is not None:
        result['packaging'] = dict(reference_image_sha256=packaging['reference_image_sha256'],
                                   image_comparison_sha256=sha((stage/'loadable-image.json').read_bytes()),
                                   uuid=packaging['uuid'])
    write_json(stage/'prepared-crc-machine.json',result)
    write_json(args.out/'prepared-crc-machine.json',result)
    return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('inputs','prepared','assignment','caller','entry','lane','wide','suffix','frame','out'):
        parser.add_argument(name,type=Path)
    parser.add_argument('--loadable-image', type=Path,
                        help='recheck the CRC projections and frame proof on a UUID-enabled packaging of the same code')
    print(run(parser.parse_args())['theorem'])
