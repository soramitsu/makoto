"""Replay the Writer ABI handoff and both returns of the linked public encoder seal."""

import argparse
import json
from itertools import product
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from field_marks import Marker, bind
from flow import signed
from macho import Image, require
from norito import sha, write_json
from release.acyclic_progress import compile_module, get_report
from utf8 import Routine


def run(image, core, out, seal, header, control, crc):
    out, seal, header, control, crc = (p.resolve() for p in (out,seal,header,control,crc))
    out.mkdir(parents=True, exist_ok=True)
    bind(core)
    entries = {'::'.join(core['fns'][i]['name'][key] for key in ('module','name')): Routine(*row)
               for i,row in image.core_entries(core).items()}
    encoder, child = entries['encoder::seal'], entries['frame::seal_frame']
    digest = sha(image.data)
    proof = get_report(seal,'frame-seal-progress.json',digest)
    require(proof['pc'] == child.base and proof['proof_sha256'] == sha((seal/'SealFrame.lean').read_bytes())
            and proof['partition_sha256'] == sha((seal/'arguments/SealPaths.lean').read_bytes()),
            'seal wrapper callee proof changed')
    for inputs in product(range(3),range(2),range(2),range(2),range(2)):
        path = Marker('seal',*inputs)
        path.exec(encoder,child.base)
        path.verify()
    require(len(encoder.seen) == len(encoder.words), 'unknown native encoder seal path')
    index, = [i for i,w in enumerate(encoder.words) if w >> 26 == 37]
    require(encoder.base + 4*(index + signed(encoder.words[index] % 2**26,26)) == child.base,
            'wrong encoder seal callee')
    lines = ['import SealFrame','import Lean','namespace EncoderSeal',
             'set_option maxRecDepth 32768','set_option maxHeartbeats 0',
             f'def base := {encoder.base}',f'def raw : Array Nat := #{list(encoder.words)}',f'def callIndex := {index}',
             'def targetPC := SealFrame.start',(HERE/'encoder_seal_machine.lean.inc').read_text(),
             (HERE/'encoder_seal_progress.lean.inc').read_text(), 'end EncoderSeal',
             'open SealPaths.Audit','open Lean in','run_cmd do',
             '  let allowed := (← collectAxioms ``SealFrame.nativeReturns) ++ #[`propext,`Classical.choice,`Quot.sound]',
             '  for ax in ← collectAxioms ``EncoderSeal.nativeReturns do',
             '    unless allowed.contains ax do throwError "unexpected dependency {ax}"',
             '  checkCoreAxioms ``EncoderSeal.shape false','  checkCoreAxioms ``EncoderSeal.stuckCall false',
             '#print axioms EncoderSeal.nativeReturns']
    proof_hash = compile_module(out,'EncoderSeal','\n'.join(lines)+'\n',
                                [out,seal,seal/'arguments',header,header/'Plain',header/'Padded',control,crc])
    result = {'image_sha256':digest,'entry':'encoder::seal','pc':encoder.base,'words':len(encoder.words),
              'call':encoder.base+4*index,'target':child.base,'proof_sha256':proof_hash,
              'domain':proof['domain'],'theorem':'EncoderSeal.nativeReturns'}
    write_json(out/'encoder-seal-progress.json',result)
    return result


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    for k in ('image','core','out','seal','header','control','crc'):
        cli.add_argument(k,type=Path)
    a=cli.parse_args()
    print(run(Image(a.image),json.loads(a.core.read_bytes()),a.out,a.seal,a.header,a.control,a.crc)['entry'])
