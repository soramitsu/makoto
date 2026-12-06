"""Transfer a returning callee's heap and result through the two decoded encoder callers."""
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from flow import linkage
from macho import Image, require
from release.encoder_span_rows import NAMES, rows, source_call
from release.span_writer_rows import lift
from saniwa.span_goals import generate as checked_decisions
from span_calls import bind

HEAP = '(Nat → BitVec 8)'
CALLEE = f'(Bool → {HEAP} → BitVec 64 → Bool × BitVec 64 × {HEAP})'

def expressions(table, mode, length):
    before = f'''let words : Array Nat := #{table}
let row := fun ok : Bool => words[((layout.val * 2 + failed.toNat) * 2 + marked.toNat) * 2 + ok.toNat]!
let idle := row false
let called := idle.testBit 3
let reply := if called then callee (idle.testBit 4) heap pos else (false, pos, heap)
let observed := row reply.1
let actual := (if observed.testBit 0 then reply.2.1 else pos, observed.testBit 1, observed.testBit 2, observed / 32, if observed.testBit 3 then reply.2.2 else heap)'''
    source = f'''let want := callee ({mode}) heap pos
let expected := if failed then (pos, true, marked, 0, heap) else (if want.1 then want.2.1 else pos, !want.1, marked || (want.1 && (layout.val == 1) && {length}), 0, want.2.2)'''
    return before, source


def models(imagefile, corefile):
    core=json.loads(corefile.read_bytes())
    image=Image(imagefile)
    ids, entries = bind(core), image.core_entries(core)
    decisions=checked_decisions(imagefile,corefile)
    start,body=entries[ids['payload','put_span']]
    imports,_=linkage(image)
    lift(start,body,imports)
    proof={}
    for name in NAMES:
        full='encoder::'+name
        address,code=entries[ids['encoder',name]]
        require(decisions[full]['address']==address,'different caller address')
        length=source_call(core,ids,name)
        tag,comparison,_,_=[x['kind'] for x in core['fns'][ids['payload',name]]['body']]
        variant=tag['Let']['rv']['Variant']['index']
        relation={'Eq':'==','Ne':'!='}[comparison['Let']['rv']['Binary']['op']]
        mode=f'layout.val {relation} {variant}'
        table=rows(name,(address,code),start)
        native,source=expressions(table,mode,length)
        proof[full] = (address, mode, native, source)
    return proof


def generate(imagefile, corefile):
    quant = f'∀ (layout : Fin 3) (failed marked : Bool) (heap : {HEAP}) (pos : BitVec 64) (callee : {CALLEE}),'
    goals = {}
    for entry,(address,_,native,source) in models(imagefile,corefile).items():
        claim='\n  '.join([quant,*native.splitlines(),*source.splitlines(),'actual = expected'])
        goals[entry] = dict(kind='SpanTransfer', address=address, proposition=claim)
    return goals

if __name__=='__main__':
    print(json.dumps(generate(*(Path(a) for a in sys.argv[1:]))))
