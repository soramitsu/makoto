"""Replay the linked seal dispatcher and callee against both signed encoder::seal clauses."""
import argparse
from copy import copy, deepcopy
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from flow import PIN, words
from macho import Image, require
from norito import digest, sha, write_json
from release import frame_primitives, header_writer_callers
from release.acyclic_progress import compile_module
from release.module_identity import objects, stale_archive_control
from release.composition_source import bind_source, signed_clauses
from release.header_writer import sat_module


def dispatcher(entry, target):
    start, code = entry
    template = (HERE/'encoder_seal_machine.lean.inc').read_text()
    return (f'import Flow\nnamespace SealDispatch\ndef base := {start}\ndef targetPC := {target}\n'
            f'def raw : Array Nat := #{list(words(code))}\n'+template+'\nend SealDispatch\n')


def changed_callee(image, entry):
    """Alter the None cursor in the real callee, even though the Makoto source ignores it."""
    pc, code = entry
    offset, = (4*i for i,w in enumerate(words(code)) if w==0xd2800001)  # MOV X1, #0
    altered = copy(image)
    data = bytearray(image.data)
    index = image.text.offset + pc - image.text.addr + offset
    struct.pack_into('<I', data, index, 0xd2800021)
    altered.data = bytes(data)
    return altered, pc+offset


def run(inputs, out):
    stage = Path(tempfile.mkdtemp(prefix='proofs-',dir=out.resolve()))
    image = Image(inputs/'image')
    raw = (inputs/'core').read_bytes()
    core = json.loads(raw)
    certificate = (inputs/'ofuda').read_bytes()
    source = bind_source(image,raw,(inputs/'artifact').read_bytes(),certificate,(inputs/'source-replay.jsonl').read_bytes())
    declarations = (inputs/'definitions').read_bytes()
    require(json.loads(certificate)['definitions']==digest('definitions',declarations), 'different signed declarations')
    definitions = stage/'MakotoPkg/Defs.lean'
    definitions.parent.mkdir()
    definitions.write_bytes(declarations)
    callee = stage/'callee'
    paths = [stage,callee,PIN/'.lake/build/lib/lean']
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,paths)))
    subprocess.run(['lean','-DautoImplicit=false','-Dlinter.unusedVariables=false','-DmaxRecDepth=4096','-DwarningAsError=true',
                    '-R',stage,'-o',definitions.with_suffix('.olean'),definitions],cwd=PIN,env=env,check=True)
    subprocess.run(['leanchecker','MakotoPkg.Defs'],cwd=PIN,env=env,check=True)
    modules = {}
    def compile(name, source):
        modules[name] = compile_module(stage,name,source,paths)
    compile('Flow',(HERE.parent/'Flow.lean').read_text())
    blocks,_ = frame_primitives.native_text(image,core)
    template = (HERE/'frame_primitives.lean.inc').read_text()
    compile('FramePrimitiveProjection',template.split('NATIVE_GOALS')[0].replace('NATIVE_PROJECTIONS',blocks)+
            '\nend Norito.Release.FramePrimitives\n')
    ids = {(f['name']['module'],f['name']['name']):i for i,f in enumerate(core['fns'])}
    entries = image.core_entries(core)
    fid = ids['encoder','seal']
    entry, child = entries[fid], entries[ids['frame','seal_frame']]
    module, projected, _, _ = header_writer_callers.native(image,core,'seal_frame')
    sat = sat_module(callee,module,projected,paths)
    compile('SealDispatch',dispatcher(entry,child[0]))
    post = signed_clauses(core, 'seal', fid)
    compile('EncoderSealResult',(HERE/'encoder_seal_result.lean.inc').read_text().replace('SIGNED_POST',post))

    changed, child_pc = changed_callee(image,child)
    _, other, _, _ = header_writer_callers.native(changed,core,'seal_frame')
    prefix = other.split('theorem outcome')[0].replace('namespace SealWriterRefusal','namespace ChangedFrameSeal')
    require(other!=projected,'failed to read the altered X1 from the callee refusal')
    bad = dict(core,fns=list(core['fns']))
    bad['fns'][fid]=deepcopy(core['fns'][fid])
    some=bad['fns'][fid]['ensures'][1]['prop']['kind']['Match'][1][0]['body']
    floor=some['kind']['Binary'][2]['kind']['Let'][1]['kind']
    require(floor=={'Int':'40'},'unexpected signed minimum frame size')
    floor['Int']='41'
    tests = [prefix,'end ChangedFrameSeal','namespace Norito.Release.SealControls',
             signed_clauses(bad, 'seal', fid),
             'open SealDispatch EncoderSealResult',
             'theorem wrongNoneCursor : SealWriterRefusal.returned 100 16 45 3 0 = 0 ∧',
             '    ChangedFrameSeal.returned 100 16 45 3 0 = 1 := by decide +kernel',
             'def s : MakotoPkg.m_encoder.T_Writer := ⟨.v_Fixed,1,40,false,false,2^64-1⟩',
             'theorem minimumFrame : EncoderSealResult.signedPost s [] (List.replicate 40 0) (some 40) ∧',
             '    ¬signedPost s [] (List.replicate 40 0) (some 40) := by',
             '  simp only [signedPost,EncoderSealResult.signedPost,s,Makoto.Seq.len,List.length_replicate]; decide +kernel']
    # A changed branch, sentinel, callee, or early return must change a real execution.
    cases = [(0x18,0x39406008,0x39406408,'failedFlag','0,true,false,true'),
             (0x24,0xb100051f,0xb100091f,'sentinel','0,false,false,true')]
    call_ix, = (i for i,w in enumerate(words(entry[1])) if w >> 26 == 37)
    original = list(words(entry[1]))[call_ix]
    cases += [(call_ix*4,original,original^1,'wrongCallee','0,false,false,true'),
              (0x2c,0xd2800001,0xd2800021,'earlyReturn','0,true,false,true')]
    controls = []
    for offset, before, after, name, args in cases:
        require(list(words(entry[1]))[offset//4]==before,'unexpected encoder seal control site')
        tests += [f'theorem {name} : execute (raw.set! {offset//4} {after}) ⟨{args}⟩ 30 base {{}} ≠',
                  f'    execute raw ⟨{args}⟩ 30 base {{}} := by decide +kernel']
        controls.append(dict(pc=entry[0]+offset, old=before, new=after, property=name))
    controls.append(dict(pc=child_pc, old=0xd2800001, new=0xd2800021, property='refused frame cursor'))
    tests.append('end Norito.Release.SealControls')
    compile('SealControls','import EncoderSealResult\n'+'\n'.join(tests))
    result = dict(proof_directory=stage.name, signed=source, image_sha256=sha(image.data), core_sha256=sha(raw),
                  entry='encoder::seal',start=entry[0],words=len(entry[1])//4, machine_sha256=sha(entry[1]),
                  callee=child[0],callee_words=len(child[1])//4,callee_sha256=sha(child[1]),callee_assertion=sat,
                  modules=modules,source_control='minimumFrame',native_mutations=controls,
                  theorem='Norito.Release.EncoderSealResult.fromMemory',
                  domain='Typed Writer fields, disjoint mapped ABI loans, normal returns of frame callees. The success bound holds for arbitrary frame effects on memory.')
    result['compiled_modules'] = objects(stage, paths)
    result['stale_module_control'] = stale_archive_control(stage, paths)
    write_json(stage/'encoder-seal.json',result)
    write_json(out/'encoder-seal.json',result)
    return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('inputs', type=Path, help='signed proof inputs containing the image, Core and definitions')
    parser.add_argument('out', type=Path)
    args = parser.parse_args()
    args.out.mkdir(parents=True,exist_ok=True)
    print(run(args.inputs,args.out)['theorem'])
