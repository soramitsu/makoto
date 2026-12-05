"""Check all linked store operands against LLVM's independent disassembly."""
from collections import Counter
from pathlib import Path
import re
import subprocess
import tempfile

from flow import words
from macho import require
from norito import sha
from release.acyclic_progress import compile_module

STORE = {'stp','str','strb','strh','stur','sturb','sturh'}


def register(spelling):
    return 31 if spelling in ('sp','xzr','wzr') else int(spelling[1:])


def instruction(mnemonic, operands):
    if mnemonic not in STORE:
        require(not mnemonic.startswith('st'), 'unrecognized LLVM store: '+mnemonic)
        return 'none'
    decoded = re.fullmatch(r'([^\[]+), \[([^\]]+)\](!|, #[-\w]+)?', operands)
    require(decoded is not None, 'unsupported LLVM addressing mode: '+operands)
    values, memory, wb = decoded.groups()
    src, parts = values.split(', '), memory.split(', ')
    pair = mnemonic=='stp'
    require(len(src)==1+pair and len(parts) in (1,2,3),'wrong decoded operand count')
    head = src[0][0]
    width = 1 if mnemonic.endswith('b') else 2 if mnemonic.endswith('h') else {'q':16,'d':8,'s':4,'w':4,'x':8}[head]
    off = 0
    if len(parts)>1 and not parts[1].startswith('#'):
        require(wb is None and not pair,'unexpected indexed pair/writeback')
        rm=parts[1]
        mod=parts[2].split() if len(parts)==3 else ['lsl']
        extend={'uxtw':2,'lsl':3,'sxtw':6,'sxtx':7}[mod[0]]
        require(rm[0]==('w' if extend in (2,6) else 'x'), 'wrong index lane')
        scale=1<<int(mod[1][1:],0) if len(mod)>1 else 1
        offset=f'.reg {register(rm)} {extend} {scale}'
    else:
        if len(parts)>1:
            off=int(parts[1][1:],0)
        offset=f'.imm ({off})'
    step=off if wb=='!' else int(wb[3:],0) if wb else None
    change='none' if step is None else f'some ({step})'
    second=f'some {register(src[1])}' if pair else 'none'
    return f'some ⟨{register(parts[0])},{offset},{change},{str(head in "qds").lower()},{register(src[0])},{second},{len(src)*width}⟩'


def check(image, out, paths):
    table={pc+4*i:w for pc in image.starts for i,w in enumerate(words(image._function_bytes(pc)))}
    with tempfile.TemporaryDirectory(dir=out) as scratch:
        candidate=Path(scratch)/'candidate.dylib'
        candidate.write_bytes(image.data)
        asm=subprocess.check_output(['xcrun','llvm-objdump','--macho','-d','--no-show-raw-insn','--print-imm-hex',candidate],text=True)
    unique,seen,counts={},set(),Counter()
    for line in asm.splitlines():
        match=re.match(r'^\s*([\da-f]+):\s+(\S+)(?:\s+(.*?))?\s*$',line)
        if match is None:
            continue
        location,op,operands=match.groups()
        pc=int(location,16)
        if pc not in table:
            continue
        require(pc not in seen,'repeated disassembly address')
        seen.add(pc)
        claim=instruction(op,(operands or '').split(' ;')[0])
        require(unique.setdefault(table[pc],claim)==claim,'same encoding with conflicting memory interpretation')
        if claim!='none':
            counts[op]+=1
    require(seen==table.keys(),'LLVM did not disassemble all linked instructions')
    name='StoreImage'
    src=['import StoreEffects','open Norito.Release.StoreEffects','namespace StoreImage','set_option maxRecDepth 65536','set_option maxHeartbeats 6000000']
    rows=sorted(unique.items())
    for i in range(0,len(rows),128):
        checks=','.join(f'(0x{w:08x},{claim})' for w,claim in rows[i:i+128])
        src.extend([f'def batch{i} : List (Nat × Option Store) := [{checks}]',
                    f'theorem decoded{i} : batch{i}.all (fun (w, want) => decide (decode w = some want)) = true := by decide +kernel'])
    src.append('end StoreImage')
    proof=compile_module(out,name,'\n'.join(src)+'\n',paths)
    return dict(image_sha256=sha(image.data),instructions=len(seen),distinct_encodings=len(rows),stores=sum(counts.values()),by_opcode=dict(counts),source_sha256=proof)
