"""Join the linked stateful field and byte writers to their signed state and byte contracts."""
import argparse
from copy import deepcopy
import json
from pathlib import Path
import struct
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from flow import PIN
from macho import Image, require
from norito import digest, sha, write_json
from release.acyclic_progress import compile_module
from release.composition_source import bind_source
from release.encoder_text_rows import source_length
from release.encoder_span_rows import NAMES, rows, source_call
from release.module_identity import check_archive, objects, stale_archive_control
from release.string_results import archived
from span_calls import bind
from utf8 import VerificationError


def mutations(name, entry, target, reference):
    start, body = entry
    checks = [(0, 1<<10, 'failed flag offset'), (4, 1<<24, 'sticky branch'), (8, 1<<5, 'sticky unit'),
              (0x24, 1<<10, 'cursor field'), (0x2c, 1<<5, 'output loan'), (0x30, 1<<5, 'source loan'),
              (0x38, 1<<10, 'layout comparison'), (0x3c, 1<<12, 'prefix mode'),
              (0x40, 1<<10, 'callee output descriptor'), (0x44, 1<<10, 'callee source descriptor'),
              (0x48, 1<<16, 'callee cursor'), (0x4c, 1, 'callee target'), (0x54, 1, 'capacity branch'),
              (0x58, 1<<10, 'writer cursor'), (0x68, 1<<10, 'writer marker'),
              (0x78, 1<<5, 'success unit'), (0x84, 1<<10, 'failure field'), (0x94, 1<<5, 'failure unit')]
    if name == 'write_field':
        checks += [(0xa0, 1<<10, 'compact layout'), (0xa8, 1<<10, 'compact marker'),
                   (0xb8, 1<<5, 'unmarked unit')]
    rejected = []
    for off, mask, label in checks:
        changed = bytearray(body)
        word, = struct.unpack_from('<I', changed, off)
        struct.pack_into('<I', changed, off, word ^ mask)
        try:
            result = rows(name, (start, changed), target)
        except (ValueError, VerificationError, KeyError, AttributeError, TypeError):
            pass
        else:
            require(reference != result, 'accepted '+name+' mutation '+label)
        rejected.append(dict(pc=start+off, property=label, old=word, new=word ^ mask))
    return rejected


def source_controls(core, ids):
    proof = ['import EncoderSpan', 'namespace Norito.Release.EncoderSpanControl',
             'open MakotoPkg.m_encoder MakotoPkg.m_payload',
             'def before : T_Writer := ⟨.v_Compact,1,0,false,false,0⟩']
    for name in NAMES:
        fid = ids['encoder', name]
        changed = dict(core, fns=list(core['fns']))
        fn = changed['fns'][fid] = deepcopy(core['fns'][fid])
        flag = fn['ensures'][0]['prop']['kind']['Call'][1][-1]['kind']
        flag['Bool'] = not flag['Bool']
        mutated = source_length(changed, fid)
        byte_mode = str(name == 'write_bytes').lower()
        marked = str(name == 'write_field').lower()
        proof.append(f"""
def {name}After : T_Writer := {{before with f_pos:=1, f_compact_length:={marked}}}
theorem {name}Marker : EncoderSpan.signed {byte_mode} before {name}After [0] [0] ∧
    ¬sf_write_state before {name}After [0] [0] {mutated} := by
  simp [EncoderSpan.signed,sf_write_state,sf_wrote,before,{name}After,Makoto.Seq.len]
""")
    proof.append('''
open EncoderSpan.Machine

def changed (bytes : Bool) (pc word : Nat) (layout : Fin 3) (ok : Bool) :=
  execute ((raw bytes).setIfInBounds (pc/4) word) (base bytes) layout ok 48 (base bytes)
    {failed:=false, marked:=false}

-- Flipping CSET EQ/NE changes a well-formed call's compact mode on each public entry.
theorem fieldMode : changed false 0x3c 0x1a9f17e2 1 true ≠ run false 1 false false true := by decide +kernel
theorem bytesMode : changed true 0x3c 0x1a9f07e2 2 true ≠ run true 2 false false true := by decide +kernel
-- A BL to itself cannot return a span result from the validated callee.
theorem wrongTarget : changed true 0x4c 0x94000000 0 false = none := by decide +kernel
-- Replacing the output cursor store with a harmless MOV leaves the caller cursor behind.
theorem lostCursor : changed false 0x58 0x52800028 0 true ≠ run false 0 false false true := by decide +kernel
''')
    return '\n'.join(proof + ['end Norito.Release.EncoderSpanControl'])


def machine_proof(entries, ids, target):
    source = (HERE/'encoder_span_machine.lean.inc').read_text().replace('HELPER_PC', str(target))
    for name, key in zip(NAMES, ('FIELD', 'BYTES'), strict=True):
        address, code = entries[ids['encoder', name]]
        words = [word for word, in struct.iter_unpack('<I', code)]
        source = source.replace(key+'_PC', str(address)).replace(key+'_WORDS', str(words))
    return source


def run(public_file, span_file, callers_file, stage):
    receipts = [public_file, span_file, callers_file]
    dependencies = [archived(path) for path in receipts]
    hashes = [sha(path.read_bytes()) for path in receipts]
    (public, archive), (span, writer), (callers, wrappers) = dependencies
    inputs = archive/'inputs'
    raw = (inputs/'core').read_bytes()
    image = Image(inputs/'image')
    cert = (inputs/'ofuda').read_bytes()
    signed = bind_source(image, raw, (inputs/'artifact').read_bytes(), cert, (inputs/'source-replay.jsonl').read_bytes())
    defs = (inputs/'definitions').read_bytes()
    require(digest('definitions', defs) == json.loads(cert)['definitions'] and
            defs == (archive/'block/MakotoPkg/Defs.lean').read_bytes(), 'different signed declarations')
    require(all(report['signed'] == signed and report['image_sha256'] == sha(image.data) for report, _ in dependencies)
            and span['byte_model_receipt_sha256'] == hashes[0] and callers['span_receipt_sha256'] == hashes[1]
            and span['theorem'] == 'Norito.Release.SpanWriter.verified'
            and callers['theorem'] == 'Norito.Release.SpanCaller.verified', 'different signed span inputs')
    require(callers['replayed_span_directory'] == 'span', 'incorrect replay directory')
    replayed = wrappers/'span'
    replay = json.loads((replayed/'span-writer.json').read_bytes())
    require({k: v for k, v in replay.items() if k != 'proof_directory'} ==
            {k: v for k, v in span.items() if k != 'proof_directory'}, 'different nested span proof')
    paths = [stage, wrappers, replayed, writer, archive, archive/'full-word', PIN/'.lake/build/lib/lean',
             archive/'block', archive/'block/words']
    core = json.loads(raw)
    ids = bind(core)
    entries = image.core_entries(core)
    target, helper = entries[ids['payload', 'put_span']]
    require(target == span['start'] and sha(helper) == span['machine_sha256'], 'different span callee')
    template = (HERE/'encoder_span_result.lean.inc').read_text()
    observed, functions = [], {}
    for name, placeholder in zip(NAMES, ('FIELD_LENGTH', 'BYTES_LENGTH'), strict=True):
        template = template.replace(placeholder, source_call(core, ids, name))
        wrapper, code = entries[ids['payload', name]]
        tied = callers['entries'][name]
        require(wrapper == tied['start'] and sha(code) == tied['machine_sha256'], 'different inlined payload '+name)
        entry = entries[ids['encoder', name]]
        table = rows(name, entry, target)
        observed.extend(table)
        functions['encoder::'+name] = dict(start=entry[0], machine_sha256=sha(entry[1]),
            instruction_words=len(entry[1])//4, discriminant_cases=len(table),
            native_mutations=mutations(name, entry, target, table))
    for report, directory in dependencies:
        check_archive(report, directory, paths)
    template = template.replace('MACHINE_PROOF', machine_proof(entries, ids, target))
    proof = compile_module(stage, 'EncoderSpan', template.replace('MACHINE_ROWS', str(observed)), paths)
    control = compile_module(stage, 'EncoderSpanControl', source_controls(core, ids), paths)
    for report, directory in dependencies:
        check_archive(report, directory, paths)
    compiled = objects(stage, paths)
    stale = stale_archive_control(stage, paths)
    require([sha(path.read_bytes()) for path in receipts] == hashes, 'span receipts changed during replay')
    return dict(proof_directory=stage.name, signed=signed, image_sha256=sha(image.data), entries=functions,
                native_callee={'payload::put_span': target}, module_sha256=proof, signed_control_sha256=control,
                observed_rows=observed, source_mutations=['write_field length flag', 'write_bytes length flag'],
                compiled_modules=compiled, stale_module_control=stale, public_receipt_sha256=hashes[0],
                span_receipt_sha256=hashes[1], caller_receipt_sha256=hashes[2],
                theorem='Norito.Release.EncoderSpan.verified', state_theorem='Norito.Release.EncoderSpan.outcome',
                instruction_theorem='Norito.Release.EncoderSpan.executed',
                instruction_controls=['field prefix mode', 'bytes prefix mode', 'direct call target', 'cursor store'],
                domain='Separate typed Writer and slice loans, nonwrapping mapped extents, private stack and returning Darwin memcpy.')


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    for key in ('public', 'span', 'callers', 'out'):
        cli.add_argument(key, type=Path)
    args = cli.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    stage = Path(tempfile.mkdtemp(prefix='proofs-', dir=args.out.resolve()))
    receipt = run(args.public, args.span, args.callers, stage)
    write_json(stage/'encoder-spans.json', receipt)
    write_json(args.out/'encoder-spans.json', receipt)
    print('Replayed encoder::write_field and encoder::write_bytes')
