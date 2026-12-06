"""Replay the signed read-only CRC vector register transitions in Lean."""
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


SOURCES = (
    ('CrcReadWide', 'crc_read_wide'),
    ('DecodedWide', 'crc_read_wide_decoded'),
    ('CrcWideTransfers', 'crc_read_wide_blocks'),
    ('CrcWideResult', 'crc_read_wide_result'),
)


def run(image_file, frame_file, tail_file, out):
    tail, prior = archived(tail_file)
    frame, root = validated_imports(frame_file)
    image = Image(image_file)
    digest = sha(image.data)
    _, data = image.symbol('_mk_crc64_xz_copy')
    require(digest == frame['image_sha256'] == tail['image_sha256']
            and sha(data) == tail['helper_sha256'], 'different CRC helper')
    require(sha(frame_file.read_bytes()) == tail['frame_receipt_sha256'],
            'different prepared-frame receipt')
    require(module(words(data)).encode() == (prior/'CrcReadSchedule.lean').read_bytes()
            and (prior/'CrcReadLaneTail.lean').read_bytes() == (HERE/'crc_read_lane_tail.lean.inc').read_bytes(),
            'different CRC instructions or single-lane semantics')
    out.mkdir(parents=True, exist_ok=True)
    stage = Path(tempfile.mkdtemp(prefix='proofs-', dir=out.resolve()))
    search = [stage, root, PIN/'.lake/build/lib/lean']
    for name in ('CrcReadSchedule', 'CrcReadLaneTail'):
        compile_module(stage, name, (prior/(name+'.lean')).read_text(), search)
    inputs = closure([stage/'CrcReadLaneTail.olean'], search, artifact_roots=search)
    assert_objects(tail['compiled_modules'], inputs)
    for name, stem in SOURCES:
        compile_module(stage, name, (HERE/(stem+'.lean.inc')).read_text(), search)
    objects = closure([stage/'CrcWideResult.olean'], search, artifact_roots=search)
    assert_objects(inputs, {key: value for key, value in objects.items() if key not in dict(SOURCES)})
    report = dict(proof_directory=stage.name, theorem='Norito.Release.CrcReadWide.vectorCall',
                  vector_theorem='Norito.Release.CrcReadWide.fromEntry',
                  state_theorem='Norito.Release.CrcReadWide.entryCount',
                  load_theorem='Norito.Release.CrcReadWide.physicalLoad',
                  mutation_controls=['swappedPmull','shiftedLoad','changedCoefficient'],
                  image_sha256=digest, helper_sha256=sha(data), compiled_modules=objects,
                  frame_receipt_sha256=sha(frame_file.read_bytes()), tail_receipt_sha256=sha(tail_file.read_bytes()),
                  vector_pcs=[675,677,683,691,701,777,821,822,862,863,865,893,914,934,945],
                  domain='Read-only vector entry PC 675 through PC 973, for every remaining byte count below 2^64. '
                         'Physical coefficients are initialized and the caller provides the memory byte stream and '
                         'the incoming Q1. The scalar entry, stack saves and final byte tail are separate lemmas.')
    write_json(stage/'crc-read-wide.json', report)
    write_json(out/'crc-read-wide.json', report)
    return report


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('image', 'frame', 'tail', 'out'):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    print(run(args.image, args.frame, args.tail, args.out)['theorem'])
