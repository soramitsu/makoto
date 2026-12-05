"""Verify the optimized put_span return and all caller bytes against its signed source clauses."""
import argparse
from copy import deepcopy
import json
from pathlib import Path
import struct
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from flow import PIN, linkage
from length_write import core_binding
from macho import Image, require
from norito import digest, sha, write_json
from release.acyclic_progress import compile_module
from release.composition_source import bind_source
from release.header_writer_core import signed_clauses
from release.normal_effects import proof_directory
from release.span_writer_rows import lift, path_module, rows_module
from span_calls import bind


def mutations(start, body, imports):
    changes = [(0x18,1<<5,'source length'),(0x38,1<<10,'width shift'),(0x4c,1,'head capacity branch'),
               (0x6c,1<<5,'payload capacity'),(0xc8,1,'continuation byte register'),
               (0x100,1,'fixed word register'),(0x104,1<<10,'fixed prefix end'),
               (0x150,1<<5,'copy destination'),(0x1d0,1,'copy import'),(0x1d4,1<<16,'returned cursor')]
    results = []
    for offset, xor, reason in changes:
        changed = bytearray(body)
        old, = struct.unpack_from('<I',changed,offset)
        struct.pack_into('<I',changed,offset,old^xor)
        try:
            lift(start,bytes(changed),imports)
        except (ValueError,KeyError) as exc:
            results.append(dict(pc=start+offset,old=old,new=old^xor,property=reason,diagnostic=str(exc)))
        else:
            raise ValueError('accepted changed span '+reason)
    return results


def run(public_file, stage):
    from release.module_identity import check_archive, objects, stale_archive_control
    public = json.loads(public_file.read_bytes())
    archive = proof_directory(public_file,public)
    require(public == json.loads((archive/'utf8-result.json').read_bytes()),'different public byte-slice model')
    inp = archive/'inputs'
    image = Image(inp/'image')
    raw = (inp/'core').read_bytes()
    source = bind_source(image,raw,(inp/'artifact').read_bytes(),(inp/'ofuda').read_bytes(),
                         (inp/'source-replay.jsonl').read_bytes())
    core = json.loads(raw)
    definitions = (inp/'definitions').read_bytes()
    require(public['image_sha256'] == sha(image.data) and
            digest('definitions',definitions) == json.loads((inp/'ofuda').read_bytes())['definitions'] and
            (archive/'block/MakotoPkg/Defs.lean').read_bytes() == definitions,
            'different signed image or declarations')
    lib = PIN/'.lake/build/lib/lean'
    require((lib/'audit/Norito/Utf8Machine.olean').read_bytes() ==
            (archive/'block/audit/Norito/Utf8Machine.olean').read_bytes(), 'different audited byte-slice machine')
    paths = [stage,archive,archive/'full-word',lib,archive/'block',archive/'block/words']
    check_archive(public,archive,paths)
    core_binding(core)
    fid = bind(core)['payload','put_span']
    start, body = image.core_entries(core)[fid]
    imports, _ = linkage(image)
    conditions = []
    rows, guards, seen = lift(start,body,imports,path_conditions=conditions)
    controls = mutations(start,body,imports)
    modules = {}

    def compile(name, text):
        modules[name] = compile_module(stage,name,text,paths)

    compile('NoritoRadix',(PIN/'audit/NativeProof/NoritoRadix.lean.inc').read_text())
    compile('SpanPrefixSource',(HERE/'span_prefix_source.lean.inc').read_text())
    compile('SpanHeap',(HERE/'span_heap.lean.inc').read_text())
    compile('SpanRows',rows_module(rows,guards,(HERE.parent/'LengthWrite.lean.inc').read_text()))
    compile('SpanPath',path_module(conditions))
    signed = signed_clauses(core,span=True)
    compile('SpanWriter',(HERE/'span_writer_result.lean.inc').read_text().replace('SIGNED_POST',signed))
    wrong = dict(core,fns=list(core['fns']))
    wrong['fns'][fid] = deepcopy(core['fns'][fid])
    arms = wrong['fns'][fid]['ensures'][0]['prop']['kind']['Match'][1]
    comparison = arms[1]['body']['kind']['Binary'][2]['kind']['Binary']
    require(comparison[0] == 'Gt','unexpected signed failure predicate')
    comparison[0] = 'Le'
    compile('SpanWriterControl','import SpanWriter\nnamespace SpanWriterControl\n'+signed_clauses(wrong,span=True)+'''
theorem changedFailureRejected : ¬signedPost [] [] [] 0 0 false false := by
  simp [signedPost,MakotoPkg.m_payload.sf_field_size,Makoto.Seq.len]
end SpanWriterControl
''')
    check_archive(public,archive,paths)
    compiled=objects(stage,paths)
    stale=stale_archive_control(stage,paths)
    return dict(compiled_modules=compiled, stale_module_control=stale, image_sha256=sha(image.data), machine_sha256=sha(body), core_sha256=sha(raw), signed=source,
                source_postcondition_sha256=sha(signed.encode()), proof_directory=stage.name, modules=modules,
                byte_model_receipt_sha256=sha(public_file.read_bytes()), entry='payload::put_span', start=start,
                typed_path_instruction_words=len(seen),function_words=len(body)//4, prefix_cases=len(rows),
                mutation_controls=controls, source_mutation='insufficient capacity inequality',
                theorem='Norito.Release.SpanWriter.verified',
                domain='Mapped, disjoint Darwin ARM64 byte slices with representable ends and a returning memcpy.')


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('public',type=Path,help='utf8-result.json for the linked signed image')
    cli.add_argument('out',type=Path)
    args = cli.parse_args()
    args.out.mkdir(parents=True,exist_ok=True)
    stage = Path(tempfile.mkdtemp(prefix='proofs-',dir=args.out.resolve()))
    result = run(args.public,stage)
    write_json(stage/'span-writer.json',result)
    write_json(args.out/'span-writer.json',result)
    print(result['entry'],result['prefix_cases'],result['typed_path_instruction_words'])
