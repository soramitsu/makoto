"""Join the signed CRC helper's single-lane vector loop, count branches and Barrett result."""
import argparse
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from flow import PIN, words
from macho import Image, require
from norito import sha, write_json
from release.acyclic_progress import compile_module
from release.crc_read_schedule import module
from release.frame_success_imports import validated_imports
from release.module_identity import assert_objects, closure
from release.string_results import archived


def run(image_file, frame_file, schedule_file, out):
    schedule, prior = archived(schedule_file)
    frame, root = validated_imports(frame_file)
    image = Image(image_file)
    digest = sha(image.data)
    _, data = image.symbol('_mk_crc64_xz_copy')
    require(digest == frame['image_sha256'] == schedule['image_sha256']
            and sha(data) == schedule['helper_sha256'], 'different CRC helper')
    require(sha(frame_file.read_bytes()) == schedule['frame_receipt_sha256'],
            'different frame receipt')
    schedule_source = module(words(data))
    require(schedule_source.encode() == (prior/'CrcReadSchedule.lean').read_bytes(),
            'schedule source differs from the instruction-derived proof')
    out.mkdir(parents=True, exist_ok=True)
    stage = Path(tempfile.mkdtemp(prefix='proofs-', dir=out.resolve()))
    search = [stage, root, PIN/'.lake/build/lib/lean']
    compile_module(stage, 'CrcReadSchedule', schedule_source, search)
    rebuilt = closure([stage/'CrcReadSchedule.olean'], search, artifact_roots=search)
    assert_objects(schedule['compiled_modules'], rebuilt)
    require(all(name in frame['compiled_modules'] and frame['compiled_modules'][name] == identity
                for name, identity in rebuilt.items() if name != 'CrcReadSchedule'), 'different frame modules')
    proof = compile_module(stage, 'CrcReadLaneTail', (HERE/'crc_read_lane_tail.lean.inc').read_text(), search)
    linked = closure([stage/'CrcReadLaneTail.olean'], search, artifact_roots=search)
    assert_objects(rebuilt, {name: value for name, value in linked.items() if name != 'CrcReadLaneTail'})
    report = dict(proof_directory=stage.name, theorem='Norito.Release.CrcReadLaneTail.shortVectorCall',
                  image_sha256=digest, helper_sha256=sha(data), compiled_modules=linked, proof_sha256=proof,
                  frame_receipt_sha256=sha(frame_file.read_bytes()), schedule_receipt_sha256=sha(schedule_file.read_bytes()),
                  tail_pcs=[950,952,953,961], direct_entry_pc=675,
                  domain='Mapped input, one physical Q1 and initialized coefficient registers at the common tail. '
                         'The direct read entry skips the wider loops when fewer than 112 bytes follow the scalar '
                         'prefix. The helper-call theorem assumes a matching scalar seed and private stack saves.')
    write_json(stage/'crc-read-lane-tail.json', report)
    write_json(out/'crc-read-lane-tail.json', report)
    return report


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('image','frame','schedule','out'):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    print(run(args.image, args.frame, args.schedule, args.out)['theorem'])
