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


def mutation_controls(table, out, paths):
    """Change address scale, index extension, pair mode, and the second stored value."""
    def select(predicate):
        return next((pc, w) for pc, w in sorted(table.items()) if predicate(w))

    # The image receipt separately identifies each decoded word with LLVM's full
    # operands. These witnesses observe the effect of changing a real operand.
    scale_pc, scale = select(lambda w: w & 0xffe0fc00 == 0xfc207800)
    ext_pc, ext = select(lambda w: w & 0xffe0fc00 == 0x38204800)
    pair_pc, pair = select(lambda w: w & 0xffc07fff == 0xa9807bfd)
    post_pc, post = select(lambda w: w & 0xfffffc00 == 0x38001400 and (w >> 5 & 31) < 31)
    def index_registers(word, value):
        base, index = word >> 5 & 31, word >> 16 & 31
        require(base != index and index < 31 and base < 31, 'unsupported address witness')
        return f'(fun r => if r = {index} then {value} else if r = {base} then 0x100 else 0)'
    scale_regs = index_registers(scale, 3)
    ext_regs = index_registers(ext, 0x80000000)
    pair_regs = '(fun r => if r = 30 then 0xc7 else 0)'
    off = ((pair >> 15 & 127) - 128) * 8
    require(off < 0 and 0x200 + off >= 0,'expected a negative pre-index pair')
    tests = [
        ('indexScale',scale_pc,scale,scale ^ (1 << 12),scale_regs,'addressOf','0x118','0x103'),
        ('indexSign',ext_pc,ext,ext ^ (1 << 15),ext_regs,'addressOf','0x80000100','0xffffffff80000100'),
        ('pairMode',pair_pc,pair,pair ^ (1 << 24),pair_regs,'addressOf',str(0x200+off),'0x200'),
        ('pairSecond',pair_pc,pair,pair | (1 << 10),pair_regs,'secondByte','0xc7','0'),
        ('postIncrement',post_pc,post,post ^ (3 << 12),'(fun _ => 0x100)','baseAfter','0x101','0x102'),
    ]
    sources = ['''import StoreEffects
open Norito.Release.StoreEffects
namespace StoreMutations
def addressOf (w : Nat) (r : Nat → W) : Option W := do
  let some s ← decode w | none
  return address s r 0x200
def baseAfter (w : Nat) (r : Nat → W) : Option W := do
  let some s ← decode w | none
  updatedBase s r 0x200
def secondByte (w : Nat) (r : Nat → W) : Option (BitVec 8) := do
  let some s ← decode w | none
  return execute s r (fun _ => 0) 0x200 (fun _ => 0x42) (address s r 0x200 + 8)''']
    rows = []
    for name, pc, word, changed, regs, observe, before, after in tests:
        rows.append(dict(name=name,pc=pc,word=word,changed_word=changed))
        sources.append(f'theorem {name} : {observe} {word} {regs} = some {before} ∧ '
                       f'{observe} {changed} {regs} = some {after} := by decide +kernel')
    sources.append('end StoreMutations')
    proof = compile_module(out,'StoreMutations','\n'.join(sources)+'\n',paths)
    return dict(source_sha256=proof,controls=rows)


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
    tested = mutation_controls(table, out, paths)
    return dict(image_sha256=sha(image.data),instructions=len(seen),distinct_encodings=len(rows),stores=sum(counts.values()),by_opcode=dict(counts),source_sha256=proof,mutations=tested)
