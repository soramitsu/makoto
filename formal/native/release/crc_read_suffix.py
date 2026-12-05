"""Bind the scalar read continuation, table and returning stack loads to one linked CRC helper."""
import argparse
from pathlib import Path
import struct
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))

from flow import PIN, words
from macho import Image, require
from norito import sha, write_json
from release.acyclic_progress import compile_module
from release.frame_success_imports import validated_imports
from release.module_identity import assert_objects, closure
from release.string_results import archived


BLOCKS = [('Entry', 973, 976), ('Body', 976, 984), ('Exit', 111, 115)]


def literals(seq):
    return '[' + ','.join(map(hex, seq)) + ']'


def module(image):
    address, data = image.symbol('_mk_crc64_xz_copy')
    code = words(data)
    table = image.address('_mk_crc64_byte')
    numbers = struct.unpack('<256Q', image.read(table, 2048))
    source = [f'def helperBase : Nat := {address}', f'def tableBase : Nat := {table}']
    for name, start, end in BLOCKS:
        source.append(f'def raw{name} : List Nat := {literals(code[start:end])}')
    source += ['def tableWords : Array Word := #' + literals(numbers),
               'def table (b : Byte) : Word := tableWords[b.toNat]!']
    template = (HERE/'crc_read_suffix.lean.inc').read_text()
    return template.replace('GENERATED_IMAGE', '\n'.join(source))


def controls(image):
    """Flip a physical operand bit in every instruction and a byte in selected table cells."""
    _, raw = image.symbol('_mk_crc64_xz_copy')
    code = words(raw)
    source = ['import CrcReadSuffix', 'namespace Norito.Release.CrcReadSuffix']
    for name, start, end in BLOCKS:
        for pc in range(start, end):
            changed = list(code[start:end])
            changed[pc-start] ^= 1
            source.append(f'theorem operand{pc} : {literals(changed)} ≠ {name.lower()}Code := by decide +kernel')
    base = image.address('_mk_crc64_byte')
    for i in [0, 1, 128, 255]:
        changed = bytearray(image.read(base + 8 * i, 8))
        changed[i % 8] ^= 1
        value = int.from_bytes(changed, 'little')
        source.append(f'theorem table{i} : ({hex(value)} : Makoto.Crc64.Word) ≠ '
                      f'Makoto.Crc64.advance 8 (({i} : Byte).setWidth 64) := by decide +kernel')
    return '\n'.join([*source, 'end Norito.Release.CrcReadSuffix', ''])


def run(image_file, frame_file, lane_file, entry_file, out):
    frame, root = validated_imports(frame_file)
    lane, lane_dir = archived(lane_file)
    entry, entry_dir = archived(entry_file)
    image = Image(image_file)
    digest = sha(image.data)
    _, helper = image.symbol('_mk_crc64_xz_copy')
    table = image.address('_mk_crc64_byte')
    require(digest == frame['image_sha256'] == lane['image_sha256'] == entry['image_sha256']
            and sha(helper) == lane['helper_sha256'] == entry['helper_sha256'], 'different CRC machine inputs')
    require(entry['frame_receipt_sha256'] == lane['frame_receipt_sha256'] == sha(frame_file.read_bytes())
            and entry['lane_receipt_sha256'] == sha(lane_file.read_bytes()), 'different prerequisite receipts')

    out.mkdir(parents=True, exist_ok=True)
    stage = Path(tempfile.mkdtemp(prefix='proofs-', dir=out.resolve()))
    search = [stage, entry_dir, lane_dir, root, PIN/'.lake/build/lib/lean']
    imported = closure([entry_dir/'CrcReadEntry.olean'], search, artifact_roots=search)
    assert_objects(entry['compiled_modules'], imported)
    proof = compile_module(stage, 'CrcReadSuffix', module(image), search)
    compiled = closure([stage/'CrcReadSuffix.olean'], search, artifact_roots=search)
    assert_objects(imported, {k: v for k, v in compiled.items() if k != 'CrcReadSuffix'})
    negative = compile_module(stage, 'CrcReadSuffixControls', controls(image), search)
    report = dict(theorem='Norito.Release.CrcReadSuffix.fromWindow', proof_directory=stage.name,
                  image_sha256=digest, helper_sha256=sha(helper), crc_table_sha256=sha(image.read(table, 2048)),
                  proof_sha256=proof, compiled_modules=compiled, entry_receipt_sha256=sha(entry_file.read_bytes()),
                  lane_receipt_sha256=sha(lane_file.read_bytes()), frame_receipt_sha256=sha(frame_file.read_bytes()),
                  machine_pcs=[pc for _, start, end in BLOCKS for pc in range(start, end)],
                  mutation_source_sha256=negative, operand_mutations=15, table_mutations=[0, 1, 128, 255],
                  domain='Read-only continuation from PC 973, arbitrary Barrett X8, physical X10 and X11 < 16. '
                         'The image supplies the immutable linked table. Input and private stack are mapped '
                         'without wrapping and disjoint. The block semantics project live registers and heap effects.')
    write_json(stage/'crc-read-suffix.json', report)
    write_json(out/'crc-read-suffix.json', report)
    return report


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('image', 'frame', 'lane', 'entry', 'out'):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    print(run(args.image, args.frame, args.lane, args.entry, args.out)['theorem'])
