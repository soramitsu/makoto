"""Check the signed, read-only CRC helper's initializer, stack frame, and short returns."""
import argparse
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))

import crc64_edges as arm
from flow import PIN, words
from macho import Image, require
from norito import sha, write_json
from release.acyclic_progress import compile_module
from release.frame_success_imports import validated_imports
from release.module_identity import assert_objects, closure
from release.string_results import archived


def form(bits, length):
    """Transpose affine output bits into the Lean evaluator's reverse-byte order."""
    def column(k):
        return sum(1 << i for i, bit in enumerate(bits) if bit >> k & 1)

    # Bit 0 is the constant, 1..64 the free seed, and 65 onward the input.
    require(all(b >> (65 + 8 * length) == 0 and not (b >> 1 & ((1 << 64) - 1)) for b in bits),
            'prologue used a free seed or bytes outside its consumed prefix')
    rows = [[column(65 + 8 * i + j) for j in range(8)] for i in reversed(range(length))]
    encoded = ','.join('[' + ','.join(map(hex, row)) + ']' for row in rows)
    return f'⟨{hex(column(0))},[{encoded}]⟩'


def extract(image, code):
    address, _ = image.symbol('_mk_crc64_xz_copy')
    require(tuple(code[:2]) == arm.SAVE, 'unexpected callee-save stores')
    table = arm.Table(image)
    paths, short, wide = {}, [], []
    constants, stack_words = None, None
    for residue in range(16):
        for long in (False, True):
            data = arm.inputs(64, 128 if long else residue * 8)
            size = arm.Long(residue) if long else residue
            cpu = arm.CPU(image, table, address, code, arm.zext(arm.MASK, 64), data,
                          size, False, False)
            cpu.run([675] if long else [])
            require(not cpu.writes, 'read-only entry wrote the input')
            paths[('long' if long else 'short') + str(residue)] = sorted(cpu.seen)
            if not long:
                require(cpu.pc is None and cpu.stack == 4, 'short return did not restore the saved registers')
                pairs = tuple(code[i] for i in sorted(cpu.seen) if code[i] in arm.SAVE + arm.RESTORE)
                require(len(pairs) == 4 and (stack_words is None or pairs == stack_words),
                        'inconsistent stack sequence')
                stack_words = pairs
                short.append(form(arm.zext(cpu.x[0], 64), residue))
                continue

            consumed = residue if residue >= 8 else 16
            require(cpu.pc == 675 and cpu.stack == 2
                    and cpu.x[10] == arm.Offset('src', consumed)
                    and cpu.x[11] == arm.Long(residue, -consumed), 'incorrect vector entry pointers or stack')
            values = tuple(cpu.x[i] for i in (8, 9, 12, 13)) + (arm.literal(cpu.v[0]),)
            require(constants is None or values == constants, 'coefficient varies across scalar partitions')
            constants = values
            wide.append(form(cpu.v[1], consumed))

    def cases(name, ty, rows):
        branches = ''.join(f'  | {i} => {row}\n' for i, row in enumerate(rows))
        return f'def {name} : Nat → {ty}\n{branches}  | _ => default\n'

    x8, x9, x12, x13, q0 = constants
    regs = (f'def constants (r : Nat) : Word := match r with\n'
            f'  | 8 => {hex(x8)}\n  | 9 => {hex(x9)}\n  | 12 => {hex(x12)}\n'
            f'  | 13 => {hex(x13)}\n  | _ => 0\ndef q0 : Wide := {hex(q0)}\n')
    stack = 'def stackWords : List Nat := [' + ','.join(map(hex, stack_words)) + ']\n'
    return stack + cases('shortResult', 'CrcAffine.Forms', short) + cases('initialQ1', 'WideForm', wide) + regs, paths


def mutation_controls(image, code, source, paths):
    restore = next(i for i, w in enumerate(code) if w == arm.RESTORE[1])
    controls = [(0, 1), (1, 1), (2, 0x400), (4, 0x20), (27, 0x20), (28, 1), (674, 1), (restore, 1)]
    for pc, mask in controls:
        changed = list(code)
        changed[pc] ^= mask
        try:
            result = extract(image, changed)
        except (ValueError, TypeError, KeyError, IndexError, AssertionError):
            continue
        require(result != (source, paths), f'undetected prologue mutation at PC {pc}')
    return controls


def run(image_file, frame_file, schedule_file, lane_file, out):
    frame, root = validated_imports(frame_file)
    lane, parent = archived(lane_file)
    schedule, _ = archived(schedule_file)
    image = Image(image_file)
    _, data = image.symbol('_mk_crc64_xz_copy')
    digest = sha(image.data)
    require(digest == frame['image_sha256'] == lane['image_sha256'] == schedule['image_sha256']
            and sha(data) == lane['helper_sha256'] == schedule['helper_sha256'], 'different CRC machine inputs')
    require(lane['frame_receipt_sha256'] == sha(frame_file.read_bytes())
            and lane['schedule_receipt_sha256'] == sha(schedule_file.read_bytes()), 'different prerequisite receipts')
    code = words(data)
    source, paths = extract(image, code)
    controls = mutation_controls(image, code, source, paths)
    out.mkdir(parents=True, exist_ok=True)
    stage = Path(tempfile.mkdtemp(prefix='proofs-', dir=out.resolve()))
    search = [stage, parent, root, PIN/'.lake/build/lib/lean']
    inputs = closure([parent/'CrcReadLaneTail.olean'], search, artifact_roots=search)
    assert_objects(lane['compiled_modules'], inputs)
    template = (HERE/'crc_read_entry.lean.inc').read_text()
    proof = compile_module(stage, 'CrcReadEntry', template.replace('GENERATED_REGISTERS', source), search)
    compiled = closure([stage/'CrcReadEntry.olean'], search, artifact_roots=search)
    assert_objects(inputs, {k: v for k, v in compiled.items() if k != 'CrcReadEntry'})
    report = dict(theorem='Norito.Release.CrcReadEntry.fromCall', proof_directory=stage.name, proof_sha256=proof,
                  helper_sha256=sha(data), image_sha256=digest, paths=paths, mutations=controls,
                  unique_reached_words=len(set().union(*map(set, paths.values()))), compiled_modules=compiled,
                  lane_receipt_sha256=sha(lane_file.read_bytes()), frame_receipt_sha256=sha(frame_file.read_bytes()),
                  domain='X0=null, mapped 64-bit input, private nonoverlapping 32-byte save area. '
                         'The complete call covers 0–119 bytes. Vector entry covers all 16 residues. '
                         'Python symbolically executes the scalar instructions with affine input bits.')
    write_json(stage/'crc-read-entry.json', report)
    write_json(out/'crc-read-entry.json', report)
    return report


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('image', 'frame', 'schedule', 'lane', 'out'):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    print(run(args.image, args.frame, args.schedule, args.lane, args.out)['theorem'])
