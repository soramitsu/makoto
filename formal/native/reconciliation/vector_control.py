"""Compare the linked Rust controls of the collected and vector trials.

The two timed images stay data. Check the whole ref_record body and its
eight cold slice_index_fail calls, including the source metadata and the
failure routine's message and formatting targets up to panic_fmt. The
benchmark driver separately pins the candidate text and Rust sources.
"""
from hashlib import sha256
from pathlib import Path
import json
from tempfile import TemporaryDirectory

if __package__:
    from . import arm, image_integrity as integrity, path_evidence
else:
    import arm
    import image_integrity as integrity
    import path_evidence

from core_binding import encoded, run_checker

CHECKS = "reconciliation/vector_checks"
require = arm.require
REFERENCES = {
    "chain": (integrity.PRIMARY, integrity.REPEAT, *integrity.REPLICAS),
    "slices": integrity.SLICES,
}


def exercise(suite, observe):
    observations = []
    for request in json.loads(run_checker(CHECKS, ["requests", suite], [])):
        try:
            observations.append(observe(*request))
        except ValueError as error:
            observations.append(str(error))
    return run_checker(CHECKS, ["check", suite], [encoded(observations)]).decode()


def _project(image):
    """Supply checked Mach-O ranges to the native Rust control reader."""
    def function(suffix):
        address, raw = arm.unique(image, suffix)
        return [address, image._ranges[address][0], len(raw)]

    loop = function("_4main6corpus10ref_record")
    fail = function("_4core5slice5index16slice_index_fail")
    panic, _ = arm.unique(image, "_4core9panicking9panic_fmt")
    strings = image._section("__TEXT", "__cstring")
    image.read(strings.addr, strings.size)
    data = image._section("__DATA_CONST", "__const")
    entries = [[rows[0][0], name.encode("utf-8", "surrogateescape").hex(),
                *image._ranges.get(rows[0][0], ())]
               for name, rows in image._symbols.items()
               if len(rows) == 1 and rows[0][1] == image.text]
    return encoded([*loop, *fail, panic, strings.addr, strings.offset, strings.size,
                    data.addr, data.offset, data.size, data.backed,
                    sorted(image.rebases), sorted(image.bindings), entries])


def _compare(before, after, kind):
    return json.loads(run_checker(CHECKS, ["compare", kind],
                                  [before.data, _project(before), after.data, _project(after)]))


def audit(before: Path, after: Path, kind: str):
    """Compare two measure files. Only the admitted reference links may be the baseline."""
    require(kind in REFERENCES, "unknown timing driver")
    with TemporaryDirectory(prefix="rust-control-") as tmp:
        images = []
        for i, path in enumerate((before, after)):
            raw = path_evidence.read_regular(path, 0x100000, "timing driver")
            if not i:
                require(sha256(raw).hexdigest() in REFERENCES[kind], "wrong Rust baseline")
            snapshot = Path(tmp) / str(i)
            snapshot.write_bytes(raw)
            images.append(arm.Image(snapshot))
    result = _compare(*images, kind)
    for image in images:
        op, size, at, length = integrity.words(image.data, 2040, 4)
        require((op, size) == (29, 16) and at+length == len(image.data), "unexpected signature range")
        integrity.check_signature(image.data, at, executable_size=image.text.size)
    return result


def controls(before, after, kind):
    """Replay native edit requests against both linked timing archives."""
    report = audit(before, after, kind)
    image = arm.Image(after)
    requests = run_checker(CHECKS, ["edits"], [image.data, _project(image)])
    rejected = []
    with TemporaryDirectory(prefix="rust-control-edits-") as tmp:
        path = Path(tmp) / "measure"
        for pos, bit, expected in json.loads(requests):
            changed = bytearray(image.data)
            changed[pos + bit//8] ^= 1 << (bit % 8)
            path.write_bytes(changed)
            try:
                audit(before, path, kind)
            except ValueError as error:
                require(str(error) == expected, f"unexpected failure at {pos}: {error}")
                rejected.append(str(error))
            else:
                raise ValueError(f"accepted Rust edit at {pos}")
    return dict(report=report, rejected=rejected)


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--controls", type=Path, required=True, metavar="ARCHIVES")
    parser.add_argument("--kind", choices=REFERENCES, required=True)
    args = parser.parse_args()
    pair = [args.controls / name / args.kind / "measure"
            for name in ("niuepay-collected", "niuepay-vector")]
    print(json.dumps(controls(*pair, args.kind), indent=2))
