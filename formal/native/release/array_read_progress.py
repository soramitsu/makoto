"""Replay progress of a linked strided array reader or writer and its reachable loop mutation."""

import argparse
import json
from pathlib import Path
import struct
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from arrays import bind, run as run_containers
from core_binding import binding_digest, encoded, run_checker
from macho import Image, require
from norito import sha, write_json
from release.acyclic_progress import compile_module
from utf8 import Routine


def paths(routine, mode):
    code = struct.pack(f'<{len(routine.words)}I', *routine.words)
    plan, seen = json.loads(run_checker('release/array_plans', [mode], [code]))
    routine.seen.update(seen)
    return plan


def read_paths(routine):
    return paths(routine, 'read')


def write_paths(routine):
    return paths(routine, 'write')


def check_containers(image, core, out):
    """Check the inlined array routines and the encoder's direct call."""
    return run_containers(image, core, out, write_paths, read_paths)


def run(image, core, out):
    subset = [f for f in core['fns'] if f['name']['module'] == 'payload'
              and f['name']['name'] in ('get_le', 'array_stride', 'read_array')]
    types = [t for t in core['types'] if any(t.get(k, {}).get('name', {}).get('name') in ('Layout', 'Option')
                                              for k in ('Enum', 'Struct'))]
    fid, = (i for i, f in enumerate(core['fns']) if f['name'] == {'module': 'payload', 'name': 'read_array'})
    pc, code = image.core_entries(core)[fid]
    routine = Routine(pc, code)
    lanes = read_paths(routine)
    metadata = encoded(dict(pc=pc, image_sha256=sha(image.data), core_bound=binding_digest(core, [subset, types]),
                            core_routine_sha256=sha(encoded([subset, types])), lanes=lanes, seen=sorted(routine.seen)))
    templates = (HERE/'array_read_progress.lean.inc', HERE/'array_read_progress_machine.lean.inc',
                 HERE/'array_paths/reader.lean.inc')
    source, report = json.loads(run_checker('release/array_paths', ['reader'], [code, metadata],
                                           trailing=templates))
    out = Path(out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    report['proof_sha256'] = compile_module(out, 'ArrayReadProgress', source, [out])
    report['olean_sha256'] = sha((out/'ArrayReadProgress.olean').read_bytes())
    write_json(out/'array-read-progress.json', report)
    return report


def run_writer(image, core, out):
    functions = [f for f in core['fns'] if f['name']['module'] == 'payload'
                 and f['name']['name'] in ('array_stride', 'put_le', 'write_array')]
    types = [t for t in core['types'] if any(t.get(k, {}).get('name', {}).get('name') in ('Layout', 'Option')
                                              for k in ('Enum', 'Struct'))]
    bound = binding_digest(core, [functions, types])
    fid, = (i for i, f in enumerate(core['fns']) if f['name'] == {'module': 'payload', 'name': 'write_array'})
    pc, code = image.core_entries(core)[fid]
    metadata = encoded(dict(pc=pc, core_bound=bound, image_sha256=sha(image.data)))
    templates = (HERE/'array_write_progress.lean.inc', HERE/'array_write_progress_machine.lean.inc',
                 HERE/'array_paths/completion.lean.inc')
    source, report = json.loads(run_checker('release/array_paths', ['progress'], [code, metadata],
                                            trailing=templates))
    # Keep the container lift's separate fixed-instruction and header-plan check.
    require(write_paths(Routine(pc, code)) == [[1, 0, 0, 0, 0, 0, 0, 0, None], [1, None], [None]],
            'incorrect header and payload plan')
    out = Path(out).resolve()
    out.mkdir(exist_ok=True, parents=True)
    report['proof_sha256'] = compile_module(out, 'ArrayWriteProgress', source, [out])
    report['olean_sha256'] = sha((out/'ArrayWriteProgress.olean').read_bytes())
    write_json(out/'array-write-progress.json', report)
    return report


def run_encoder(image, core, out, payload):
    ids = bind(core)
    entries = image.core_entries(core)
    pc, code = entries[ids['encoder', 'write_array']]
    target, callee = entries[ids['payload', 'write_array']]
    metadata = encoded(dict(pc=pc, target=target, image_sha256=sha(image.data)))
    out, payload = out.resolve(), payload.resolve()
    inputs = (payload/'array-write-progress.json', payload/'ArrayWriteProgress.lean',
              payload/'ArrayWriteProgress.olean', HERE/'encoder_array_progress.lean.inc',
              HERE/'array_paths/encoder.lean.inc')
    source, report = json.loads(run_checker('release/array_paths', ['encoder'], [code, metadata, callee],
                                            trailing=inputs))
    out.mkdir(exist_ok=True, parents=True)
    report['proof_sha256'] = compile_module(out, 'EncoderArray', source, [out, payload])
    report['olean_sha256'] = sha((out/'EncoderArray.olean').read_bytes())
    write_json(out/'encoder-array-progress.json', report)
    return report


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    mode = p.add_mutually_exclusive_group()
    mode.add_argument('--write', action='store_true', help='check the array writer')
    mode.add_argument('--encoder', type=Path, metavar='PAYLOAD',
                      help='check the encoder against a replayed --write directory')
    for key in ('image','core','out'):
        p.add_argument('--'+key, required=True, type=Path)
    args = p.parse_args()
    image, core = Image(args.image), json.loads(args.core.read_bytes())
    if args.encoder:
        report = run_encoder(image, core, args.out, args.encoder)
    else:
        report = (run_writer if args.write else run)(image, core, args.out)
    print(report['theorem'])
