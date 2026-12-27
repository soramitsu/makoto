"""Bridge the existing Mach-O, symbolic execution and Lean engines to Makoto."""

import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from crc64_machine import check as crc64
from macho import Image
from norito import write_json
from prepared import obligation, run as preflight
from prepared_frame import run as frame
from release.crc64_progress import run as crc_progress
from release.prevalidated import ReleaseFrame


def unique(pairs):
    # The symbolic executor and the byte-oriented reader must agree on fields.
    record = dict(pairs)
    if len(record) != len(pairs):
        raise ValueError("duplicate key in emitted Core")
    return record


def observation(trace, name, state):
    if name in trace:
        raise ValueError("duplicate frame observation")
    trace[name] = {key: getattr(state, key) for key in
                   ("nonempty", "padded", "caller_instructions", "crc_calls", "zero_calls")}


def invoke(task, image, output, *args):
    if task == "obligation":
        core, goal = args
        source = json.loads(core.read_bytes(), object_pairs_hook=unique)
        proof, result = obligation(Image(image), source, release=True)
        goal.write_bytes(proof.encode())
    elif task == "preflight":
        core, folder = args
        result = preflight(image, core, folder, release=True)
    elif task == "crc64":
        result = crc64(image, "_mk_crc64_update", True)
    elif task == "progress":
        folder, = args
        result = crc_progress(image, None, folder)
    elif task == "frame":
        folder, observations, *archive = args
        trace = {}
        result = frame(image, folder, *archive, path_type=ReleaseFrame,
                       on_verified=lambda name, state: observation(trace, name, state))
        write_json(observations, trace)
    else:
        raise ValueError("unknown machine proof")
    write_json(output, result)


if __name__ == "__main__":
    invoke(sys.argv[1], *map(Path, sys.argv[2:]))
