"""Check the linked owned Text writer against its signed source contract."""
import argparse
from copy import deepcopy
import json
from pathlib import Path
import struct
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from flow import linkage, PIN
from length_write import arith, lit
from macho import Image, require
from norito import sha, write_json
from release.acyclic_progress import compile_module
from release.module_identity import objects, stale_archive_control, check_archive
from release import container_bulk, container_writers, encoder_text_rows, memory_domains
from release.composition_source import bind_source
from release.header_writer_core import signed_clauses
from release.link_slot_memory_tags import AtInstruction
from release.normal_effects import proof_directory
from release.span_writer_rows import SpanTrace
from span_calls import bind


def projection(start, body, imports):
    r = AtInstruction(start,body)
    container_bulk.preflight(r,True)
    r.fixed(0x90,[0xb400034a])
    proof, digits, guards = [], [], []
    for k in (1,2,3):
        t=SpanTrace(k,True)
        t.hi=min(t.hi,65536)
        regs={1:t.start,3:'src',8:t.end,9:'data',10:lit(1),11:arith(t.end,'-',t.start),19:t.value}
        container_writers.execute(r,t,'write',1,False,False,False,(0x90,0x150,regs))
        require((regs[3],regs[8],regs[9],regs[19])==('src',t.end,'data',t.value),'changed Text copy operands')
        proof.append(t.lemma(f'text{k}'))
        proof.append(f'def cond{k} (v pos lim : Int) : Prop := '+(' ∧ '.join(t.guards) or 'True'))
        guards.append(f'cond{k}')
        digits.append('['+','.join(f'({shift},{str(marker).lower()})' for shift,marker in t.digits)+']')
    proof.append('def digits : List (List (Nat × Bool)) := ['+','.join(digits)+']')
    proof.append('def prefixTable : List (Int → Int → Int → Prop) := ['+','.join(guards)+']')
    container_bulk.copy_tail(r,True,imports)
    for positive,name in [(False,'zeroCopy'),(True,'positiveCopy')]:
        proof.append(memory_domains.bulk_path(r,True,positive,0x224))
        decls,goals=memory_domains.bulk_path(r,True,positive,0x224,predicates=True)
        proof.append('\n'.join([f'def {name} (out outLen atByte src srcLen n : Nat) : Prop :=',*decls,
                                '  '+' ∧ '.join(goals)]))
    return '\n'.join(proof),len(r.seen)

def controls(entry,imports):
    start,body=entry
    changes=[(0x10,1<<5,'used field offset'),(0x14,1<<5,'object argument'),
             (0x1c,1<<24,'layout branch'),(0x40,1<<10,'used bound'),(0x6c,1<<16,'remaining capacity'),
             (0x104,1,'fixed low byte'),(0x108,1<<10,'fixed high byte'),(0x110,1,'fixed zero fill'),
             (0xc8,1<<5,'continuation marker'),(0x148,1,'last compact digit'),
             (0x218,1<<5,'empty return cursor'),(0x224,1,'memcpy import'),(0x228,1<<16,'copy return cursor')]
    rejected=[]
    for off,mask,label in changes:
        altered=bytearray(body)
        word,=struct.unpack_from('<I',body,off)
        struct.pack_into('<I',altered,off,word^mask)
        try:
            projection(start,altered,imports)
        except (ValueError,KeyError) as exc:
            rejected.append(dict(pc=start+off,old=word,new=word^mask,property=label,reason=str(exc)))
        else:
            raise ValueError('accepted a changed Text writer '+label)
    return rejected


def run(public_file,out):
    from release import span_writer_result
    public=json.loads(public_file.read_bytes())
    public_archive=proof_directory(public_file,public)
    inputs=public_archive/'inputs'
    image=Image(inputs/'image')
    core_raw=(inputs/'core').read_bytes()
    core=json.loads(core_raw)
    source=bind_source(image,core_raw,(inputs/'artifact').read_bytes(),(inputs/'ofuda').read_bytes(),
                       (inputs/'source-replay.jsonl').read_bytes())
    ids = bind(core)
    entries = image.core_entries(core)
    fid = ids['text', 'write']
    entry = entries[fid]
    imports,_=linkage(image)
    table,count=projection(*entry,imports)
    changes=controls(entry,imports)
    out.mkdir(exist_ok=True,parents=True)
    stage=Path(tempfile.mkdtemp(prefix='proofs-',dir=out.resolve()))
    span=stage/'span'
    span.mkdir()
    dependency=span_writer_result.run(public_file,span)
    require(dependency['image_sha256']==sha(image.data) and dependency['signed']==source,
            'different native image or signed source for shared byte and prefix semantics')
    write_json(span/'span-writer.json',dependency)
    paths=[stage,span,public_archive,public_archive/'full-word',PIN/'.lake/build/lib/lean',
           public_archive/'block',public_archive/'block/words']
    rows=compile_module(stage,'TextRows',(HERE/'text_writer_rows.lean.inc').read_text().replace('MACHINE_TABLE',table),paths)
    check_archive(dependency, span, paths)
    post=signed_clauses(core,owned_text=True)
    theorem=compile_module(stage,'TextWriter',(HERE/'text_writer_result.lean.inc').read_text().replace('SIGNED_POST',post),paths)
    wrong = dict(core,fns=list(core['fns']))
    wrong['fns'][fid] = deepcopy(core['fns'][fid])
    failure = wrong['fns'][fid]['ensures'][0]['prop']['kind']['Match'][1][1]['body']
    capacity = failure['kind']['Binary'][2]['kind']['Binary'][2]['kind']['Binary']
    require(capacity[0] == 'Gt','changed Text failure predicate')
    capacity[0] = 'Le'
    control_source = '\n'.join(['import TextWriter','namespace TextWriteControl',signed_clauses(wrong,owned_text=True),
        'theorem wrongCapacityRefused (bytes : List Int) :',
        '    Norito.Release.TextWriter.signedPost [] [] 0 0 .v_Fixed ⟨bytes,0⟩ false ∧',
        '    ¬signedPost [] [] 0 0 .v_Fixed ⟨bytes,0⟩ false := by',
        '  simp [signedPost,Norito.Release.TextWriter.signedPost,Makoto.Seq.len]', 'end TextWriteControl'])
    source_control=compile_module(stage,'TextWriteControl',control_source,paths)
    encoder = encoder_text_rows.compile_checks(stage, core, entries, ids, paths)
    result=dict(public_receipt_sha256=sha(public_file.read_bytes()), encoder=encoder, image_sha256=sha(image.data),source=source,core_sha256=sha(core_raw),
                entry='text::write',start=entry[0],machine_sha256=sha(entry[1]),function_words=len(entry[1])//4,
                reached_instruction_words=count,prefix_classes=4,mutation_controls=changes,proof_directory=stage.name,
                signed_post_sha256=sha(post.encode()),row_module_sha256=rows,proof_sha256=theorem,
                source_mutation_sha256=source_control,span_receipt_sha256=sha((span/'span-writer.json').read_bytes()),
                theorem='Norito.Release.TextWriter.verified',
                domain='Darwin arm64 mapped nonwrapping disjoint Text and output with a returning memcpy.')
    check_archive(dependency, span, paths)
    check_archive(public, public_archive, paths)
    result['compiled_modules'] = objects(stage, paths)
    result['stale_module_control'] = stale_archive_control(stage, paths)
    write_json(stage/'text-writer.json',result)
    write_json(out/'text-writer.json',result)
    return result


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('public',type=Path,help='signed utf8-result.json for the optimized library')
    cli.add_argument('out',type=Path)
    args=cli.parse_args()
    result=run(args.public,args.out)
    print(result['entry'], result['reached_instruction_words'], len(result['mutation_controls']))
    print(result['encoder']['entry'], result['encoder']['machine_words'], len(result['encoder']['mutation_controls']))
