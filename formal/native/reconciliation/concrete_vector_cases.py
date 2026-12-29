"""Transport for the AdvSIMD program and snapshot generator."""

from functools import lru_cache
import struct

import integrated_float_reference as fp
import integrated_float_trials as trial
import operand_proofs as proof
from open_operands import check

HOST = struct.Struct("<16Q")
FRAME = struct.Struct("<15Q")
REQUEST = struct.Struct("<17Q")
SETUP = {w: fp.classify(w, 295, "fmov") for w in (fp.DLOW, fp.DHIGH)}
PACKAGE = "reconciliation/simd_trials"


def source(words):
    # Only pass selectors computed by the authenticated dispatch reader.
    folder = proof.HERE / "simd_trials"
    data = struct.pack(f"<{len(words)}I", *words)
    files = [data, (folder / "observer.s.in").read_bytes(), (folder / "observer.c.in").read_bytes()]
    assembly, host = proof.run_checker(PACKAGE, ["observer"], files).split(b"\0")
    return assembly, host


@lru_cache(maxsize=1)
def _seeds():
    data = proof.run_checker(PACKAGE, ["seeds"], [])
    check(len(data) == FRAME.size * 4, "wrong AdvSIMD seed count")
    return tuple(FRAME.iter_unpack(data))


def seeds():
    return list(_seeds())


def _packet(mode, data):
    raw = proof.run_checker(PACKAGE, [mode], [data])
    count, = struct.unpack_from("<I", raw)
    start = 4 * (1 + count)
    check(count <= 512 and len(raw) == start + trial.STATE.size * (1 + count), "wrong trial extent")
    return list(struct.unpack_from(f"<{count}I", raw, 4)), bytearray(raw[start:])


def program(frame, requests):
    data = bytearray(FRAME.pack(*frame))
    for word, tag, result in requests:
        check(len(result) == 15, "wrong state projection")
        data.extend(REQUEST.pack(word, tag, *result))
    return _packet("program", data)


def groups(frame, requests):
    for i in range(0, len(requests), 64):
        yield program(frame, requests[i:i+64])


def trap(word, tag, disabled):
    label = "disabled" if disabled else "invalid"
    return label, *_packet(label, struct.pack("<QQ", word, tag))
