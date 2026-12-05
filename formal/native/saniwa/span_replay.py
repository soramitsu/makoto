"""Replay the two portable caller objects against the instruction-checked stateful writer rows."""
import argparse
from pathlib import Path
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from macho import Image, require
from norito import sha, write_json
from release.composition_source import bind_source
from release.string_results import archived
from saniwa.verify import native_evidence
from saniwa.span_controls import DOMAIN, check


def run(public_file, writer_file, evidence, out):
    public, public_dir = archived(public_file)
    writer, writer_dir = archived(writer_file)
    inputs = public_dir/'inputs'
    imagefile = inputs/'image'
    image = Image(imagefile)
    artifact = inputs/'artifact'
    ofuda = inputs/'ofuda'
    signed = bind_source(image, (inputs/'core').read_bytes(), artifact.read_bytes(), ofuda.read_bytes(),
                         (inputs/'source-replay.jsonl').read_bytes())
    require(signed == public['signed'] == writer['signed'] and
            writer['public_receipt_sha256'] == sha(public_file.read_bytes()) and
            writer['image_sha256'] == public['image_sha256'] == sha(image.data), 'different signed caller inputs')
    require(writer['instruction_theorem'] == 'Norito.Release.EncoderSpan.executed' and
            writer['compiled_modules']['EncoderSpan']['source_sha256'] == sha((writer_dir/'EncoderSpan.lean').read_bytes()) and
            writer['compiled_modules']['EncoderSpan']['object_sha256'] == sha((writer_dir/'EncoderSpan.olean').read_bytes()),
            'different instruction theorem')
    out.mkdir(parents=True,exist_ok=True)
    stage = Path(tempfile.mkdtemp(prefix='proofs-',dir=out.resolve()))
    _, replay = native_evidence(imagefile,artifact,ofuda,stage/'replay',evidence,spans=True)
    require(set(replay['entries'])==set(writer['entries']) and replay['source_certificate']==signed['ofuda'],
            'different replayed objects or certificate')
    controls = check(imagefile,artifact,ofuda,stage/'replay/native.a2.json',replay,stage/'controls')
    for name,entry in controls['entries'].items():
        require(all(writer['entries'][name][k]==v for k,v in entry.items()),'different instruction entry '+name)
    require(controls['observed_rows']==writer['observed_rows'], 'different rows from the instruction-checked caller')
    result = dict(replay, **{k:v for k,v in controls.items() if k!='entries'}, proof_directory=stage.name,
                  instruction_receipt_sha256=sha(writer_file.read_bytes()), signed=signed, domain=DOMAIN)
    write_json(stage/'portable-spans.json',result)
    write_json(out/'portable-spans.json',result)
    return result


if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ('public','writer','evidence','out'):
        parser.add_argument(name,type=Path)
    a=parser.parse_args()
    print(run(a.public,a.writer,a.evidence,a.out)['entries'])
