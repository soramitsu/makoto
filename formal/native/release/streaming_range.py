"""Verify the released seeded CRC64-XZ range against its linked table and exact ARM64 loop."""
import argparse
import json
from pathlib import Path
import struct
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from flow import PIN,signed,words
from macho import Image,require
from norito import sha,write_json
from release.acyclic_progress import compile_module


def evidence(image, core):
    """Extract the native model and source from the linked function and immutable table."""
    fid,=(i for i,f in enumerate(core['fns']) if f['name']=={'module':'frame','name':'extend_crc_range'})
    base,raw=image.core_entries(core)[fid]
    code=words(raw)
    require(len(code)==34,'changed native CRC range layout')
    page,add=code[13:15]
    require(page&0x9f00001f==0x9000000c and add&0xffc003ff==0x9100018c,'incorrect linked nibble table')
    off=signed(((page>>5)%2**19)*4+((page>>29)%4),21)*4096
    addr=(base+52)//4096*4096+off+(add>>10)%4096
    tables=image.read(addr,128)
    values=list(struct.unpack('<16Q',tables))
    incs=('streaming_range.lean.inc','streaming_range_loop.lean.inc','streaming_range_entry.lean.inc')
    src=['import Makoto.Crc64Fold','import Lean','set_option maxRecDepth 65536','set_option maxHeartbeats 2000000',
         *( (HERE/name).read_text() for name in incs),'namespace Norito.Release.StreamingRange','open Makoto.Crc64 Makoto.Crc64Fold',
         f'def raw : List Nat := {code}',f'def plan : Plan := ⟨{addr}⟩',
         f'theorem decoded : decodePlan {base} raw = some plan := by decide +kernel',
         f'def table : List Word := {values}',
         'theorem tableExact : ∀ i : Fin 16, table[i.val]?.getD 0 = advance 4 (BitVec.ofNat 64 i.val) := by decide +kernel',
         'def Loader (slide : Nat) (m : Mem) := slide%4096=0 ∧ slide+plan.table+128≤2^64 ∧',
         '  ∀ i : Fin 16, m.word (slide+plan.table+8*i.val) = table[i.val]?.getD 0',
         'theorem linkedRange (slide : Nat) (m : Mem) (a : Args) (ptr len : Nat) (loaded : Loader slide m)',
         '    (desc : a.descriptor.toNat+16≤2^64) (data : (m.word a.descriptor.toNat).toNat=ptr)',
         '    (length : (m.word (a.descriptor.toNat+8)).toNat=len) (fit : ptr+len<2^64) :',
         f'    decodePlan {base} raw = some plan ∧ ∃ r, Run plan m slide a (charge a len) r ∧ correctReply a m ptr len r ∧',
         '      ∀ access ∈ r.reads, Allowed a.descriptor.toNat (ptr+a.start.toNat) (ptr+a.stop.toNat) (slide+plan.table) access :=',
         '  ⟨decoded,total plan slide m a ptr len desc data length fit loaded.2.1 (fun i => (loaded.2.2 i).trans (tableExact i))⟩',
         'def demo (tab : List Word) : Mem := ⟨fun _ => 0, fun p => tab[p/8]?.getD 0⟩',
         'def initial : Cpu := ⟨fun r => if r=11 then 15 else 0,[]⟩',
         'theorem changedTable : (pass (demo table) initial).x 8 = bitFinal 0 0 ∧',
         '    (pass (demo (table.set 15 ((table[15]?.getD 0) ^^^ 1))) initial).x 8 ≠ bitFinal 0 0 := by decide +kernel',
         f'theorem rejectChangedBounds : decodePlan {base} (raw.set 7 {code[7]^1}) = none := by decide +kernel',
         f'theorem rejectFrozenCounter : decodePlan {base} (raw.set 25 {code[25]^(1<<10)}) = none := by decide +kernel',
         'end Norito.Release.StreamingRange','open Lean in','run_cmd do',
         '  for n in [``Norito.Release.StreamingRange.linkedRange,``Norito.Release.StreamingRange.consumeCorrect] do',
         '    for a in ← collectAxioms n do','      unless [``propext,``Quot.sound,``Classical.choice].contains a do throwError "unexpected dependency {a}"',
         '#print axioms Norito.Release.StreamingRange.linkedRange','#print axioms Norito.Release.StreamingRange.consumeCorrect']
    source = '\n'.join(src) + '\n'
    report={'image_sha256':sha(image.data),'core_routine_sha256':sha(json.dumps(core['fns'][fid],sort_keys=True).encode()),'name':'frame::extend_crc_range','start':base,
            'function_sha256':sha(raw),'words':len(code),'table':addr,'table_sha256':sha(tables),'source_sha256':sha(source.encode()),
            'exact_linked_instruction_count':{'reversed':6,'past_end':10,'empty':14,'positive':'20+11*(end-start)'},
            'domain':'valid, immutable slice descriptor and bytes, nonwrapping one-past-the-end pointer; page-aligned loaded image and immutable nibble table',
            'theorem':'Norito.Release.StreamingRange.linkedRange','bit_specification':'Makoto.Crc64Fold.byteUpdate with complemented incoming and outgoing CRC',
            'mutation_controls':{'upper_bound':base+28,'counter':base+100,'table_entry':addr+120}}
    return source, report


def run(image, core, out):
    out = Path(out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    source, report = evidence(image, core)
    digest = compile_module(out, 'StreamingRange', source, [out, PIN/'.lake/build/lib/lean'])
    require(digest == report['source_sha256'], 'native range proof changed during replay')
    write_json(out/'streaming-range.json', report)
    return report


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for name in ('image','core','out'):p.add_argument('--'+name,type=Path,required=True)
    a=p.parse_args();print(run(Image(a.image),json.loads(a.core.read_bytes()),a.out)['exact_linked_instruction_count'])
