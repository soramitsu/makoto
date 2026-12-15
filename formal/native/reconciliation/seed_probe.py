#!/usr/bin/env python3
"""Interpret the measured ARM64 receipt generator as data.

--output builds the local Rust interpreter with rustc and verifies every
output slot and post-draw state against a Python calculation. --report
checks a retained record offline. Add --independent to recompute its
expected stream, with no compiler or retained executable involved.
"""
import argparse
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import struct
import subprocess
from tempfile import TemporaryDirectory

if __package__:
    from . import arm
else:
    import arm

START = 0x1000037A0
EXIT = 0x1000039B4
DATA = 0x10004A6D0
INPUT = 0x200000
MONTH = 1_793_530_800_000
TARIFF = (100, 200, 300, 500, 1000)
SEED = 0x0123456789ABCDEF
ROWS = 1_000_000
WORDS = (EXIT - START) // 4
IMAGE = "cea9b2c584fb741a0e71c08842b9c76380147afa6ac92c78cbd01bd8e2e50561"
CODE = "03fd273a68ceb8f55df839a23fbb7cea2c958537d94222c6106a8ad505f75d72"
INTERPRETER = "0e2483350ba033c5651563c2900ce9aa8276f2f07e96c3cba189510b2e1f2885"
REPORT = "b1e54b103c75bb0666c46e4262fe2397e8f8a2ee7f00493ffa60c7635eeda022"
PROBE = Path(__file__).with_suffix(".rs")

# Each tuple selects a bit in a word or literal before interpretation.
# The final element identifies the first divergent row or failed guard.
EDITS = (
    ("seed", 0x1000037C4, 5, 0),
    ("multiplier", 0x1000037A8, 5, 0),
    ("shift", 0x100003908, 10, 0),
    ("inverse", 0x10000381C, 5, 0),
    ("payment select", 0x100003880, 12, 0),
    ("rotate", 0x100003964, 10, 48),
    ("remainder", 0x10000398C, 10, 48),
    ("inactive time", 0x1000038AC, 10, 0),
    ("count load", 0x1000038B4, 10, 0),
    ("hash", 0x100003824, 5, 0),
    ("tariff", DATA+16, 0, 6),
    ("account", DATA, 0, 0),
    ("kind dispatch", 0x100003920, 0, 0),
    ("stride", 0x1000038FC, 15, "output cursor"),
    ("decrement", 0x100003900, 10, "row counter"),
    ("slot overlap", 0x1000038F4, 12, "store address"),
    ("escaped PC", 0x100003830, 13, "branch target"),
)


def _encode(report):
    return (json.dumps(report, sort_keys=True, indent=2, allow_nan=False) + "\n").encode("ascii")


def _inputs(run):
    path = run / "measure"
    arm.require(path.is_file() and not path.is_symlink(), "missing measured executable")
    image = arm.Image(path)
    arm.require(sha256(image.data).hexdigest() == IMAGE, "wrong generator image")
    blocks = []
    for start, length in ((START, WORDS * 4), (DATA, 48)):
        arm.require(not any(start - 8 < p < start + length for p in image.patches), "generator fixup")
        blocks.append(image.read(start, length))
    arm.require(sha256(blocks[0]).hexdigest() == CODE, "wrong generator code")
    arm.require(struct.unpack("<6Q", blocks[1]) == (7, MONTH, *TARIFF[:4]), "wrong generator literals")
    source = PROBE.read_bytes()
    arm.require(sha256(source).hexdigest() == INTERPRETER, "different local interpreter")
    return source, b"".join(blocks)


def _reference(stream=None):
    """Use the ordinary remainder operation, independent of the ARM recipes."""
    state = SEED
    mask = (1 << 64) - 1

    def draw():
        nonlocal state
        state ^= state >> 12
        state ^= (state << 25) & mask
        state ^= state >> 27
        return state * 0x2545F4914F6CDD1D & mask

    stack = bytearray((13*i & 255) ^ 0xA5 for i in range(1048))
    struct.pack_into("<Q", stack, 80, 0x1122334455667788)
    word = struct.Struct("<Q")
    time, assessed, fee = (word.unpack_from(stack, i)[0] for i in (176, 880, 368))
    field = struct.Struct("<15QBB32s6s")
    amounts = struct.pack("<4Q", *TARIFF[:4])
    nines = bytes([9])*32
    receipts, states = sha256(), sha256()
    payment = waived = zero = debit = credit = count = fees = 0
    for i in range(ROWS):
        if draw() % 5:
            kind = 1
            n = assessed = 1 + draw() % 3
            s = c = fee = n * 10 if draw() % 3 else 0
            payment += 1
            zero += c == 0
            count += n
            fees += c
            payload = nines
        else:
            kind = n = 0
            time = MONTH + 1
            s = c = TARIFF[draw() % 5]
            if not draw() % 10:
                c = draw() % s
                waived += 1
            debit += s
            credit += c
            payload = amounts

        # Unused option payloads still have physical bits. The opposite
        # arm leaves the previous time or previous assessment pair in
        # their spill slots. An absent hash retains the tariff vector.
        row = field.pack(1-kind, time, kind, 7, MONTH, 1, assessed, fee, 7, MONTH, 1,
                         s, c, s-c, n, kind, kind, payload, bytes([i & 255 ^ 0xD3])*6)
        post = word.pack(state)
        if stream is not None:
            if stream.read(160) != row:
                raise ValueError(f"receipt bytes at row {i}")
            if stream.read(8) != post:
                raise ValueError(f"generator state at row {i}")
        receipts.update(row)
        states.update(post)

    maintenance = ROWS - payment
    # Address order of the setup, payment arm, common stores and kind
    # test, maintenance arm, waiver arm, and maintenance epilogue.
    visits = ([1]*37 + [payment]*28 + [ROWS]*32 +
              [maintenance]*20 + [waived]*7 + [maintenance]*9)
    for offset, value in ((176, time), (368, fee), (688, kind), (880, assessed), (1040, TARIFF[4])):
        word.pack_into(stack, offset, value)
    stack[1008:1040] = payload
    if stream is not None:
        arm.require(stream.read(8*WORDS) == struct.pack("<133Q", *visits), "instruction counts")
        arm.require(stream.read(len(stack)) == stack, "final stack bytes")
        arm.require(stream.read(1) == b"", "unexpected generator bytes")
    return {
        "image_sha256": IMAGE, "code_sha256": CODE, "interpreter_sha256": INTERPRETER,
        "seed": SEED, "rows": ROWS, "words": WORDS, "instructions": sum(visits), "visits": visits,
        "receipts_sha256": receipts.hexdigest(), "states_sha256": states.hexdigest(),
        "stack_sha256": sha256(stack).hexdigest(), "draws": ROWS*3 + waived, "final_state": state,
        "cursor": INPUT + ROWS*160 + 122, "remaining": 0, "exit": EXIT,
        "decisions": {"payment": payment, "maintenance": maintenance, "waiver": waived, "zero_fee": zero},
        "sums": [maintenance, debit, credit, debit-credit, payment, count, fees],
        "execution_edits": {label: result for label, _, _, result in EDITS},
    }


def _execution_controls(program, binary, good):
    """Change one bit in an already extracted instruction or table entry."""
    for label, address, bit, expected in EDITS:
        changed = bytearray(binary)
        offset = address - START if address < EXIT else WORDS*4 + address - DATA
        changed[offset + bit//8] ^= 1 << (bit % 8)
        run = subprocess.run([program, "--sample"], input=changed, capture_output=True)
        if isinstance(expected, str):
            arm.require(run.returncode != 0 and expected.encode() in run.stderr,
                        "wrong guard for " + label)
        else:
            arm.require(run.returncode == 0 and len(run.stdout) == len(good),
                        "unexpected fault for " + label)
            first = next((i//168 for i, (a, b) in enumerate(zip(run.stdout, good)) if a != b), None)
            arm.require(first == expected, "wrong first mismatch for " + label)


def build(run):
    """Compile only the pinned local interpreter. Its inputs are 580 bytes of data."""
    source, binary = _inputs(run)
    with TemporaryDirectory(prefix="seed-probe-") as tmp:
        work = Path(tmp)
        (work / PROBE.name).write_bytes(source)
        program = work / "interpret"
        subprocess.run(["rustc", "--edition=2021", "-D", "warnings", "-C", "opt-level=3",
                        "-C", "overflow-checks=yes", PROBE.name, "-o", program], cwd=work, check=True)
        with (work / "observations").open("w+b") as stream:
            subprocess.run([program], input=binary, stdout=stream, check=True)
            stream.seek(0)
            report = _reference(stream)
            stream.seek(0)
            _execution_controls(program, binary, stream.read(64*168))
    return check(run, report)


def _validate(report):
    # Pin the full independent record, including types and array order.
    arm.require(sha256(_encode(report)).hexdigest() == REPORT, "changed generator report")


def check(run, report, independent=False):
    _inputs(run)
    _validate(report)
    if independent:
        arm.require(_encode(report) == _encode(_reference()), "generator regeneration")
    return report


def controls(run, report):
    """Exercise the offline record reader without running the interpreter."""
    check(run, report)
    rejected = []
    for key in report:
        changed = deepcopy(report)
        value = changed[key]
        if key == "visits":
            value[37], value[97] = value[97], value[37]
        elif key == "sums":
            value[1] += 1
        elif key == "execution_edits":
            del value["stride"]
        elif key == "decisions":
            value["payment"] -= 1
            value["maintenance"] += 1
        elif key == "remaining":
            changed[key] = False
        elif isinstance(value, str):
            changed[key] = value[::-1]
        else:
            changed[key] += 1
        try:
            _validate(changed)
        except ValueError as e:
            arm.require(str(e) == "changed generator report", "wrong rejection")
            rejected.append(key)
        else:
            raise ValueError("accepted altered " + key)
    return sorted(rejected)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--run", type=Path, required=True, help="measured delta-run directory")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--output", type=Path, help="new report from the local Rust interpreter")
    mode.add_argument("--report", type=Path, help="retained results to validate as data")
    parser.add_argument("--independent", action="store_true", help="also regenerate retained results")
    parser.add_argument("--controls", action="store_true", help="reject altered reports")
    args = parser.parse_args()
    if args.output:
        if args.output.exists():
            parser.error("choose a fresh output file")
        data = build(args.run)
        with args.output.open("xb") as dest:
            dest.write(_encode(data))
    else:
        raw = args.report.read_bytes()
        data = check(args.run, json.loads(raw), args.independent)
        arm.require(raw == _encode(data), "noncanonical report")
    print("Checked", data["rows"], "receipts and states,", data["instructions"], "instructions,",
          len(data["execution_edits"]), "instruction and table edits")
    if args.controls:
        print("Rejected", len(controls(args.run, data)), "report changes")
