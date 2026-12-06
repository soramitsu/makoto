"""Replay signed tagged reader/writer clauses against the linked Darwin ARM64 payload entries."""
import argparse
from copy import deepcopy
import json
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from flow import PIN
from macho import Image, require
from norito import digest, sha, write_json
from release.acyclic_progress import compile_module
from release.composition_source import bind_source
from release.module_identity import check_archive, objects, stale_archive_control
from release.string_results import archived, replay_assertion
from release.tagged_rows import lifted
from release.tagged_signed import declarations


def source_controls(core):
    changed = dict(core, fns=list(core['fns']))
    def visit(node):
        if isinstance(node,dict):
            yield node
            for x in node.values():
                yield from visit(x)
        elif isinstance(node,list):
            for x in node:
                yield from visit(x)
    for idx, fn in enumerate(core['fns']):
        n = fn['name']
        if n['module'] != 'payload' or n['name'] not in ('write_option','read_option'):
            continue
        copy = changed['fns'][idx] = deepcopy(fn)
        arms = copy['ensures'][0]['prop']['kind']['Match'][1]
        some = list(visit(arms[0]['body']))
        if n['name']=='read_option':
            cmp, = (t['Binary'] for t in some if 'Binary' in t and t['Binary'][0]=='Le'
                    and t['Binary'][2]['kind']=={'Int':'1'})
            cmp[0]='Gt'
        else:
            rhs, = (t['If'][2] for t in some if 'If' in t and t['If'][2]['kind']=={'Int':'0'})
            rhs['kind']={'Int':'1'}
    changed_source = declarations(changed).replace('TaggedSigned','TaggedMutated')
    return 'import TaggedSigned\n'+changed_source+'''
namespace Norito.Release.TaggedControl
open MakotoPkg.m_payload Makoto.Seq
theorem readNoneTag :
    TaggedSigned.read_option [0] 0 1 0 1 1 false true true ∧
    ¬TaggedMutated.read_option [0] 0 1 0 1 1 false true true := by
  simp [TaggedSigned.read_option,TaggedMutated.read_option,len,Makoto.Seq.get]
theorem writeNoneTag :
    TaggedSigned.write_option [9] [0] [] 0 1 false false true ∧
    ¬TaggedMutated.write_option [9] [0] [] 0 1 false false true := by
  simp [TaggedSigned.write_option,TaggedMutated.write_option,sf_wrote,len,Makoto.Seq.get]
  omega
end Norito.Release.TaggedControl
'''


AUDIT = '''import TaggedReadBytes
import TaggedWriteBytes
import TaggedControl
namespace Norito.Release.TaggedAudit
open Lean in
run_cmd do
  let fixed ← collectAxioms ``PrefixImage.releaseFixedValue
  for th in [``TaggedReadBytes.verified, ``TaggedReader.publicResults, ``TaggedWriteBytes.verified,
             ``TaggedControl.readNoneTag, ``TaggedControl.writeNoneTag] do
    for ax in ← collectAxioms th do
      unless fixed.contains ax || #[`propext,`Classical.choice,`Quot.sound].contains ax do
        throwError "unexpected tagged theorem axiom {ax}"
#print axioms TaggedReadBytes.verified
#print axioms TaggedReader.publicResults
#print axioms TaggedWriteBytes.verified
end Norito.Release.TaggedAudit
'''


def run(public_file, span_file, string_file, stage):
    public, archive = archived(public_file)
    span, writer = archived(span_file)
    strings, reader = archived(string_file)
    dependencies = [(public,archive),(span,writer),(strings,reader)]
    receipts = [public_file,span_file,string_file]
    fingerprints = [sha(path.read_bytes()) for path in receipts]
    inputs = archive/'inputs'
    image = Image(inputs/'image')
    raw = (inputs/'core').read_bytes()
    core = json.loads(raw)
    cert = (inputs/'ofuda').read_bytes()
    source = bind_source(image,raw,(inputs/'artifact').read_bytes(),cert,(inputs/'source-replay.jsonl').read_bytes())
    require(public['signed']==strings['signed']==span['signed']==source and
            strings['image_sha256']==span['image_sha256']==public['image_sha256']==sha(image.data) and
            strings['validator_receipt_sha256']==span['byte_model_receipt_sha256']==fingerprints[0]
            and strings['span_writer_receipt_sha256']==fingerprints[1], 'different signed tagged inputs')
    defs=(inputs/'definitions').read_bytes()
    require(json.loads(cert)['definitions']==digest('definitions',defs) and
            defs==(archive/'block/MakotoPkg/Defs.lean').read_bytes(), 'different signed package definitions')
    for receipt, path in [(span,writer),(strings,reader)]:
        for name, expected in receipt['modules'].items():
            require(sha((path/(name+'.lean')).read_bytes())==expected, 'changed verified callee module '+name)
    fixed=strings['fixed_width_proof']
    require(sha((reader/'fixed/PrefixImage.lean').read_bytes())==fixed['source'], 'changed fixed prefix module')
    replay_assertion(reader/'fixed',fixed['cnf'],fixed['lrat'])
    funcs={f['name']['name']:i for i,f in enumerate(core['fns']) if f['name']['module']=='payload'}
    entries=image.core_entries(core)
    for key,row in [('put_span',span),('get_prefix',strings['entries']['get_prefix'])]:
        start,code=entries[funcs[key]]
        require(row['machine_sha256']==sha(code) and row.get('start',row.get('address'))==start,
                'wrong tagged callee '+key)
    paths=[stage,reader,reader/'fixed',writer,archive,archive/'full-word',PIN/'.lake/build/lib/lean',
           archive/'block',archive/'block/words']
    for report,directory in dependencies:
        check_archive(report,directory,paths)
    read,write,metadata,controls = lifted(image,core)
    modules={}
    def compile(name,source_text):
        modules[name] = compile_module(stage,name,source_text,paths)
    compile('TaggedSigned',declarations(core))
    compile('TaggedRows',(HERE/'tagged_rows.lean.inc').read_text().replace('READ_ROWS',str(read)).replace('WRITE_ROWS',str(write)))
    for module,file in [('TaggedReader','tagged_reader'),('TaggedWriter','tagged_writer'),
                        ('TaggedReadBytes','tagged_read_bytes'),('TaggedWriteBytes','tagged_write_bytes')]:
        compile(module,(HERE/(file+'.lean.inc')).read_text())
    compile('TaggedControl',source_controls(core))
    compile('TaggedAudit',AUDIT)
    for report,directory in dependencies:
        check_archive(report,directory,paths)
    compiled=objects(stage,paths)
    stale=stale_archive_control(stage,paths)
    require([sha(path.read_bytes()) for path in receipts]==fingerprints,'tagged input receipt changed')
    return dict(compiled_modules=compiled,stale_module_control=stale,proof_directory=stage.name,signed=source,image_sha256=sha(image.data),core_sha256=sha(raw),
                entries=metadata,modules=modules,read_rows=len(read),write_rows=len(write),native_mutations=controls,
                source_mutations=['read_option tag bound','write_option absent tag byte'],
                validator_receipt_sha256=fingerprints[0],span_receipt_sha256=fingerprints[1],prefix_receipt_sha256=fingerprints[2],
                source_theorems=['TaggedReadBytes.verified','TaggedReader.publicResults','TaggedWriteBytes.verified'],
                scope='All layouts, source-valid disjoint slices and return storage on Darwin ARM64. Byte projections separate stack scratch and assume returning memcpy.')

if __name__ == '__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    for key in ('public','span','strings','out'):
        cli.add_argument(key,type=Path)
    args=cli.parse_args()
    args.out.mkdir(parents=True,exist_ok=True)
    stage=Path(tempfile.mkdtemp(prefix='proofs-',dir=args.out.resolve()))
    result=run(args.public,args.span,args.strings,stage)
    write_json(stage/'tagged-results.json',result)
    write_json(args.out/'tagged-results.json',result)
    print(len(result['entries']),sum(r['instruction_words'] for r in result['entries'].values()),len(result['native_mutations']))
