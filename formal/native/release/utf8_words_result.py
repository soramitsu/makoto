"""Join the private utf8_words clone to its signed scanner on its borrowed-range domain."""
import argparse
import copy
import json
from pathlib import Path
import struct
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from flow import linkage, PIN
from macho import Image, require
from norito import sha, write_json
from release.acyclic_progress import compile_module
from utf8 import Routine, VerificationError, check_words


def contract(core, fn):
    def shape(term):
        if isinstance(term,list):
            return [shape(v) for v in term]
        if isinstance(term,dict) and 'kind' in term:
            return shape(term['kind'])
        if isinstance(term,dict):
            return {k:shape(v) for k,v in term.items()}
        return term
    start, end = [{'Lift':{'Local':i}} for i in (1,2)]
    data = {'View':{'Local':0}}
    bounds = {'Binary':['And',{'Binary':['Le',start,end]},{'Binary':['Le',end,{'SeqLen':data}]}]}
    scan, = [i for i,f in enumerate(core['spec_fns']) if f['name']=={'module':'simdutf8','name':'scan'}]
    check = {'Binary':['Eq','Result',{'Call':[scan,[data,start,end,{'Int':'0'}]]}]}
    require([shape(v['prop']) for v in fn['requires']]==[bounds] and
            [shape(v['prop']) for v in fn['ensures']]==[{'Binary':['Implies',bounds,check]}],
            'private UTF-8 scanner contract differs from proved theorem')


def qualify(verified, archive, stage):
    public = json.loads((archive/'utf8-result.json').read_bytes())
    require(public==verified and public['theorem']=='Norito.Release.Utf8Complete.validator', 'wrong public UTF-8 theorem')
    inputs = archive/'inputs'
    image = Image(inputs/'image')
    core_bytes = (inputs/'core').read_bytes()
    core = json.loads(core_bytes)
    require(sha(image.data)==public['image_sha256'] and sha(core_bytes)==public['signed']['checked_core_sha256'],
            'private UTF-8 kernel differs from qualified public image')
    entries = image.core_entries(core)
    ids = {(f['name']['module'],f['name']['name']):i for i,f in enumerate(core['fns'])}
    fid = ids['simdutf8','utf8_words']
    fn = core['fns'][fid]
    contract(core,fn)
    wrong_history = copy.deepcopy(fn)
    args = wrong_history['ensures'][0]['prop']['kind']['Binary'][2]['kind']['Binary'][2]['kind']['Call'][1]
    args[3]['kind']['Int']='1'
    wrong_range = copy.deepcopy(fn)
    wrong_range['requires'][0]['prop']['kind']['Binary'][1]['kind']['Binary'][0]='Lt'
    for label,mutant in [('initial history',wrong_history),('inclusive start bound',wrong_range)]:
        try:
            contract(core,mutant)
        except ValueError:
            continue
        raise ValueError('accepted private UTF-8 source mutation: '+label)
    addr, body = entries[fid]
    ref = Routine(*entries[ids['simdutf8','valid_utf8']])
    imports,_ = linkage(image)
    covered = check_words(image,core,entries,ref,imports,True)
    require(covered==public['checked_entries']['simdutf8::utf8_words'], 'private native coverage differs')
    controls = [('empty return',0x38,1<<5),('rejected return',0x51c,1<<5),
                ('nonempty skip branch',0x34,1<<5),('ordered range check',0x24,1)]
    for name,pc,mask in controls:
        changed = bytearray(body)
        op, = struct.unpack_from('<I',body,pc)
        struct.pack_into('<I',changed,pc,op^mask)
        try:
            check_words(image,core,entries|{fid:(addr,bytes(changed))},ref,imports,True)
        except VerificationError:
            continue
        raise ValueError('accepted private UTF-8 mutation: '+name)
    roots = [stage,archive,archive/'full-word',archive/'block',archive/'block/words',PIN/'.lake/build/lib/lean']
    proof = compile_module(stage,'Utf8WordsResult',(HERE/'utf8_words_result.lean.inc').read_text(),roots)
    result = dict(theorem='Norito.Release.Utf8WordsResult.returned', proof_sha256=proof,
                  proof_object_sha256=sha((stage/'Utf8WordsResult.olean').read_bytes()),
                  public_receipt_sha256=sha((archive/'utf8-result.json').read_bytes()),public_proof_directory=str(archive),
                  image_sha256=sha(image.data),signed_core_sha256=public['signed']['signed_core_sha256'],
                  entry='simdutf8::utf8_words',entry_address=addr,machine_sha256=sha(body),checked_instructions=covered,
                  domain='start <= end <= length, as required by the signed private function.',
                  rejected_mutations=[label for label,_,_ in controls], rejected_source_mutations=['initial history','inclusive start bound'],
                  verifier_sha256=sha(Path(__file__).read_bytes()))
    write_json(stage/'utf8-words-result.json',result)
    return result


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('public',type=Path,help='output directory of a completed utf8_result.py check')
    cli.add_argument('out',type=Path)
    args=cli.parse_args()
    receipt=json.loads((args.public/'utf8-result.json').read_bytes())
    args.out.mkdir(parents=True,exist_ok=True)
    stage=Path(tempfile.mkdtemp(dir=args.out.resolve(),prefix='proofs-'))
    result=qualify(receipt,(args.public/receipt['proof_directory']).resolve(),stage)
    write_json(args.out/'utf8-words-result.json',result|{'proof_directory':stage.name})
