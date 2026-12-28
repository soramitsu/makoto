"""Prove the signed eight-byte UTF-8 source predicate equivalent to its scalar lanes."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from flow import PIN
from core_binding import verify_frame as verify
from macho import Image, require
from norito import digest, sha, write_json
from release.acyclic_progress import compile_module
from release.composition_source import bind_source


def controls(spec, out, paths):
    decl = spec.decode().split('def m_simdutf8.sf_block_ok ',1)[1].split('\ndef ',1)[0].strip()
    rows = [('overlong',0xe0,0x8080,0xe0e0e0e0e0e0e0e0,0xe2e2e2e2e2e2e2e2),
            ('maximumScalar',0xf4,0x808090,0x0c0c0c0c0c0c0c0c,0x0b0b0b0b0b0b0b0b)]
    lines = ['import MakotoPkg.Defs','namespace Norito.Release.Utf8BlockControls',
             'set_option maxRecDepth 8192','set_option maxHeartbeats 2000000']
    for name,prev,word,old,new in rows:
        before = f'({old} : Int)'
        require(decl.count(before) == 1, 'unexpected signed UTF-8 mask')
        lines.extend([f'def {name} '+decl.replace(before,f'({new} : Int)'),
            f'theorem {name}Changed : ¬ MakotoPkg.m_simdutf8.sf_block_ok {word} {prev<<56} ∧ {name} {word} {prev<<56} := by',
            f'  unfold MakotoPkg.m_simdutf8.sf_block_ok {name} MakotoPkg.m_simdutf8.sf_equal_mask',
            '  decide +kernel'])
    lines.append('end Norito.Release.Utf8BlockControls')
    return compile_module(out,'Utf8BlockControls','\n'.join(lines)+'\n',paths)


def run(inputs, out):
    inputs, out = inputs.resolve(), out.resolve()
    image = Image(inputs/'image')
    source = bind_source(image, (inputs/'core').read_bytes(), (inputs/'artifact').read_bytes(),
                         (inputs/'ofuda').read_bytes(), (inputs/'source-replay.jsonl').read_bytes())
    spec = (inputs/'definitions').read_bytes()
    require(json.loads((inputs/'ofuda').read_bytes())['definitions'] == digest('definitions',spec),
            'wrong signed UTF-8 definitions')
    part = out / 'words'
    words = (HERE / 'utf8_block_source_words.lean.inc').read_text()
    verify(part, 'Utf8BlockWords', 'Norito.Release.Utf8BlockSource.packedLanes', words, namespace_audit=True)
    paths = [out, part, PIN/'.lake/build/lib/lean']
    defs = out/'MakotoPkg/Defs.lean'
    defs.parent.mkdir(parents=True,exist_ok=True)
    defs.write_bytes(spec)
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,paths)))
    subprocess.run(['lean','-DautoImplicit=false','-Dlinter.unusedVariables=false','-DmaxRecDepth=4096',
                    '-DwarningAsError=true','-R',out,'-o',defs.with_suffix('.olean'),defs],cwd=PIN,env=env,check=True)
    subprocess.run(['leanchecker','MakotoPkg.Defs'],env=env,cwd=PIN,check=True)
    joined = compile_module(out,'Utf8BlockSource',(HERE/'utf8_block_source.lean.inc').read_text(),paths)
    report=dict(source=source, definitions_sha256=sha(spec),image_sha256=sha(image.data),
                word_proof_sha256=sha((part/'Utf8BlockWords.lean').read_bytes()),
                cnf_sha256=sha((part/'problem.cnf').read_bytes()), lrat_sha256=sha((part/'refutation.lrat').read_bytes()),
                source_proof_sha256=joined, mutation_proof_sha256=controls(spec,out,paths),
                theorem='Norito.Release.Utf8BlockSource.block',
                domain='All 64-bit current and previous words with the previous final byte at most 0xF4.')
    write_json(out/'utf8-block-source.json',report)
    return report


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('inputs',type=Path)
    cli.add_argument('out',type=Path)
    args = cli.parse_args()
    print(run(args.inputs,args.out)['theorem'])
