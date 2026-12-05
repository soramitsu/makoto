"""Bind the linked arbitrary-offset little-endian writer to its three signed clauses."""
import argparse
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from release.header_writer import HERE, PIN, compile_module, sat_module, word_projection
from release.header_writer_core import HeaderBody,signed_clauses
from macho import require
from norito import sha,write_json


def source(core):
    index,fn=next((i,f) for i,f in enumerate(core['fns']) if f['name']=={'module':'frame','name':'write_word'})
    require(fn['ret']=='Unit' and not fn['public'] and len(fn['ensures'])==3,'unexpected word writer interface')
    body=HeaderBody(core,fn,index)
    body.values={1:'off',2:'size'}
    text=body.translate()
    head,program=text.split('\n',1)
    require(head.startswith('def coreByte '),'expected word byte observer')
    projection='def coreByte (off : Nat) (size : BitVec 64) (j : Nat) (old : BitVec 8) :=\n'+program
    return (HERE/'frame_word_source.lean.inc').read_text().replace('SIGNED_BODY',projection).replace('SIGNED_CLAUSES',signed_clauses(core,word_only=True))


def changed_store(image, core, out, paths):
    import struct
    from flow import words
    index=next(i for i,f in enumerate(core['fns']) if f['name']=={'module':'frame','name':'write_word'})
    entries=image.core_entries(core);pc,code=entries[index]
    ops=words(code)
    # STR X2,[X8,X1] becomes STR X1,[X8,X1] at the valid fitted-slice branch.
    expected=0xf8216902
    require(ops.count(expected)==1,'linked full-width store has changed')
    changed=bytearray(code)
    where=ops.index(expected)
    struct.pack_into('<I',changed,4*where,(expected&~31)|1)
    class ChangedImage:
        def core_entries(self, _):
            return [((pc,bytes(changed)) if i==index else entry) for i,entry in enumerate(entries)]
        def __getattr__(self, name):
            return getattr(image,name)
    different=word_projection(ChangedImage(),core,True).split('theorem normal')[0].replace('FrameWordRange','FrameWordRangeControl')
    different+='''
theorem counterexample :
    (run 64 31 165 31 0).1 = true ∧ (run 64 31 165 31 0).2 = 31 ∧ (run 64 31 165 31 0).2 ≠ 165 := by decide
end FrameWordRangeControl
'''
    return dict(pc=pc+4*where,original=expected,altered=(expected&~31)|1,source=compile_module(out,'FrameWordRangeControl',different,paths))


def run(inputs, header, writers, out):
    import json
    from release import header_contract
    from release.composition_source import bind_source
    inputs,header,writers,out=(p.resolve() for p in (inputs,header,writers,out))
    out.mkdir(exist_ok=True,parents=True)
    image,core,_,ids=header_contract.inputs(*(inputs/p for p in ('image','core','artifact','ofuda','definitions')))
    signed=bind_source(image,(inputs/'core').read_bytes(),(inputs/'artifact').read_bytes(),(inputs/'ofuda').read_bytes(),(inputs/'source-replay.jsonl').read_bytes())
    report=json.loads((writers/'header-writer.json').read_bytes())
    require(ids['core']==report['core'] and report['ofuda']==ids['ofuda'] and ids['image_sha256']==report['image_sha256'] and
            ids['source_sha256']==report['definitions_sha256'] and (header/'MakotoPkg/Defs.lean').read_bytes()==(inputs/'definitions').read_bytes(),
            'header and general word store inputs differ')
    paths=[out,out/'native',writers,writers/'bits',header,PIN/'.lake/build/lib/lean']
    sat=sat_module(out/'native','FrameWordRange',word_projection(image,core,True),paths)
    checked=compile_module(out,'FrameWordSource',source(core),paths)
    control=changed_store(image,core,out,paths)
    ofuda=json.loads((inputs/'ofuda').read_bytes());clauses=[o['id'] for o in ofuda['obligations'] if o['class']=='postcondition' and o['id'].startswith('frame::write_word#')]
    require(clauses,'word store source obligation missing')
    result={'private_routine':'frame::write_word','theorem':'Norito.Release.FrameWordSource.verified','domain':'arbitrary offset, offset + 8 ≤ capacity, writable byte-slice ABI',
            'preservation':'all observed bytes outside [offset,offset+8)','source':signed,'image_sha256':ids['image_sha256'],
            'ofuda':ids['ofuda'],'core':ids['core'],'proof':checked,'native':sat,'control':control,'source_postconditions':clauses}
    write_json(out/'frame-word.json',result)
    return result

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('frame_proofs',type=Path,help='checked frame archive containing inputs and header')
    parser.add_argument('writers',type=Path,help='checked directory containing header-writer.json')
    parser.add_argument('out',type=Path)
    args=parser.parse_args()
    report=run(args.frame_proofs/'inputs',args.frame_proofs/'header',args.writers,args.out)
    print(f"Checked {report['private_routine']} against all of its signed postconditions.")
