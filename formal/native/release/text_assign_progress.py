"""Replay the native Text assignment, including the complete linked UTF-8 validator."""

import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from flow import linkage
from macho import Image, require
from norito import sha, write_json
from release.acyclic_progress import compile_module, get_report
from release.control_bounds import successors
from text_object import bind, release_assign
from utf8 import Routine


def run(image, core, out, utf8, control, *, vector=None, scalar=None):
    out, utf8, control = (p.resolve() for p in (out,utf8,control))
    out.mkdir(exist_ok=True, parents=True)
    bind(core)
    rows = {'::'.join(core['fns'][i]['name'][key] for key in ('module','name')):Routine(*r)
            for i,r in image.core_entries(core).items()}
    caller = rows['text::assign']
    validator = rows['simdutf8::valid_utf8']
    info = get_report(utf8, 'utf8-complete.json', sha(image.data))
    require(info['start'] == validator.base and info['main_instruction_bound'] == '88*(end-start)+404'
            and info['source_sha256'] == sha((utf8/'Utf8Complete.lean').read_bytes()), 'stale UTF-8 proof')
    vector = (vector or utf8/'vector').resolve()
    scalar = (scalar or utf8/'scalar').resolve()
    get_report(vector, 'utf8-progress.json', info['image_sha256'])
    get_report(scalar, 'utf8-scalar-progress.json', info['image_sha256'])
    get_report(control, 'bounds.json', sha(image.data))
    imports, _ = linkage(image)
    memcpy, = [p for p,n in imports.items() if n == '_memcpy']
    release_assign(caller, validator.base, imports, {})
    start = caller.base
    branches = [0x20,0x4c,0x50,0x5c,0x70]

    def trace(tests):
        pc = start
        seen = set()
        while pc not in seen:
            seen.add(pc)
            word = caller.words[(pc-start)//4]
            kind, dests = successors(pc, word, imports, {}, {validator.base}, None)
            if kind == 'return':
                return len(seen)
            if kind == 'choose':
                pc = dests[int(tests[branches.index(pc-start)])]
            elif kind == 'call':
                require(dests[0] == validator.base, 'unexpected assignment callee')
                pc = dests[1]
            else:
                require(kind == 'next', 'unexpected import or trap')
                pc = dests[0]
        raise ValueError('cyclic assignment trace')
    lengths = [trace(t) for t in [(False,False,False,False,False),(True,True,False,False,False),
                                  (True,False,True,False,False),(True,False,False,False,True)]]
    print('Caller instructions for oversized, invalid, empty and copied strings:', lengths, flush=True)
    defs = ['import Utf8Complete','import ControlBounds','import Lean','namespace TextAssign',
            'set_option maxRecDepth 65536','set_option maxHeartbeats 0',f'def start := {start}',
            f'def raw : Array Nat := #{list(caller.words)}', f'def validatorPC := {validator.base}',
            f'def memcpyPC := {memcpy}', f'def env : Norito.Native.Flow.Env := ⟨#[{validator.base}],#[{memcpy}],#[],#[]⟩']
    body = (HERE/'text_assign_progress.lean.inc').read_text()
    audit = """end TextAssign
run_cmd do
  for n in [``TextAssign.finishes, ``TextAssign.copyBranchMutation] do
    for ax in ← Lean.collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
#print axioms TextAssign.finishes
"""
    proof = compile_module(out, 'TextAssign', '\n'.join(defs)+'\n'+body+'\n'+audit,
                           [out, utf8, vector, scalar, control])
    maximum = 88*65535 + 404 + max(lengths)
    result = {'image_sha256':sha(image.data), 'proof_sha256':proof, 'entries':{'text::assign':
              {'pc':start, 'instruction_bound_including_ret':maximum, 'caller_path_lengths':lengths}},
              'callee':validator.base,'memcpy':memcpy,'theorem':'TextAssign.finishes',
              'mutation':{'address':start+0x70, 'original':caller.words[0x70//4], 'replacement':0x54000002},
              'domain':'valid disjoint mutable Text and immutable slice, normal private Darwin stack and returning memcpy'}
    write_json(out/'text-assign-progress.json', result)
    return result


if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    for key in ('image','core','utf8','control','out'):
        parser.add_argument(key,type=Path)
    parser.add_argument('--vector', type=Path)
    parser.add_argument('--scalar', type=Path)
    args=parser.parse_args()
    print(run(Image(args.image), json.loads(args.core.read_bytes()), args.out,args.utf8,args.control,
              vector=args.vector,scalar=args.scalar)['entries'])
