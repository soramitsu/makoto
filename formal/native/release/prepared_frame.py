"""Check the three public encoder calls and the frame or unchanged memory on refusal on the same heap."""
import argparse
from pathlib import Path
import shutil
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from flow import PIN
from macho import require
from norito import sha, write_json
from release.acyclic_progress import compile_module
from release.frame_success_imports import validated_imports
from release.module_identity import assert_objects, check_archive, closure, stale_archive_control
from release.string_results import archived


def merge_imports(dest, dependencies):
    """Place validated modules under one root so Lean resolves both audit namespaces together."""
    dest.mkdir()
    support = PIN / '.lake/build/lib/lean'
    identities = {}
    for expected, roots in dependencies:
        for name, identity in expected.items():
            require(all(part.isidentifier() for part in name.split('.')), 'invalid module name')
            rel = Path(*name.split('.'))
            prior = identities.setdefault(name, identity)
            require(prior == identity, 'conflicting shared compiled module '+name)
            target = (dest / rel).with_suffix('.olean')
            if target.exists():
                continue
            obj = next(((root / rel).with_suffix('.olean') for root in roots
                        if (root / rel).with_suffix('.olean').is_file()), None)
            require(obj is not None, 'missing checked module '+name)
            src = ((PIN / rel) if obj.is_relative_to(support) else obj).with_suffix('.lean')
            require(sha(obj.read_bytes()) == identity['object_sha256'] and sha(src.read_bytes()) == identity['source_sha256'],
                    'different linked proof input '+name)
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(obj, target)
            shutil.copyfile(src, target.with_suffix('.lean'))
    return identities


def run(public_file, text_file, start_file, seal_file, prepared_file, frame_file, out):
    public, utf = archived(public_file)
    text, writer = archived(text_file)
    start, init = archived(start_file)
    seal, end = archived(seal_file)
    prepared, sequence = archived(prepared_file)
    frame, frame_root = validated_imports(frame_file, prepared_file=prepared_file)
    image = prepared['image_sha256']
    source = prepared['signed']
    require(all(r['image_sha256']==image for r in [frame, public, text, start, seal]), 'different native image')
    require(all(frame['signed'][k] == source[k] for k in ('core','ofuda','checked_core_sha256','signed_core_sha256')),
            'different signed frame Core')
    require(prepared['start_receipt_sha256'] == sha(start_file.read_bytes()) and
            prepared['seal_receipt_sha256'] == sha(seal_file.read_bytes()) and
            start['encoder_text_receipt_sha256'] == sha(text_file.read_bytes()) and
            text['public_receipt_sha256'] == sha(public_file.read_bytes()), 'different prerequisites')
    paths = [sequence,init,init/'bits',end,end/'callee',writer,writer/'span',utf,utf/'full-word',
             PIN/'.lake/build/lib/lean',utf/'block',utf/'block/words']
    checked = check_archive(prepared, sequence, paths)
    stage = Path(tempfile.mkdtemp(prefix='proofs-', dir=out.resolve()))
    imports = stage / 'imports'
    bound = merge_imports(imports, [(checked,paths), (frame['compiled_modules'],[frame_root])])
    search = [stage,imports,PIN/'.lake/build/lib/lean']
    validated_imports(frame_file, paths=search)
    proof = compile_module(stage, 'PreparedFrame', (HERE/'prepared_frame.lean.inc').read_text(), search)
    controls = compile_module(stage, 'PreparedFrameControls', '''import PreparedFrame
namespace Norito.Release.PreparedFrame.Controls
open HeaderContract
def pre : List Byte := List.replicate 40 0
def schema : List Byte := List.replicate 16 0
def wire (data : List Byte) := FrameSuccess.completed pre data [] schema .v_Compact 2
theorem changedPayload : atByte (wire [1,0x41]) 31 ≠ atByte (wire [1,0x42]) 31 := by decide +kernel
theorem copyLengthPrefix : atByte (wire [1,0x41]) 40 = 1 ∧ atByte (wire [1,0x41]) 41 = 0x41 := by decide +kernel
/-- Store the test length in the eight physical length bytes of the owned object. -/
def input (used : Nat) : SpanHeap.Heap := fun address =>
  if 65536 ≤ address ∧ address < 65544 then
    BitVec.ofNat 8 (used / 256^(address-65536))
  else 0x5a

def req (cap alignment : SpanHeap.W) : Request := ⟨70000,cap,0,alignment,800000,900000,900016⟩

theorem empty : admitted (req 41 1) (input 0) ∧ ¬ admitted (req 40 1) (input 0) := by decide +kernel
theorem twoDigits : admitted (req 168 1) (input 127) ∧ admitted (req 170 1) (input 128) ∧
    ¬ admitted (req 169 1) (input 128) := by decide +kernel
theorem threeDigits : admitted (req 16425 1) (input 16383) ∧ admitted (req 16427 1) (input 16384) ∧
    ¬ admitted (req 16426 1) (input 16384) := by decide +kernel
theorem maximumText : admitted (req 65578 1) (input 65535) ∧ ¬ admitted (req 65578 1) (input 65536) := by decide +kernel
theorem alignment : admitted (req 49 16) (input 0) ∧ ¬ admitted (req 48 16) (input 0) ∧
    ¬ admitted (req 128 3) (input 0) ∧ ¬ admitted (req 128 0) (input 0) := by decide +kernel
theorem overflowingLength : ¬ admitted (req 128 1) (input 18446744073709551615) := by decide +kernel
theorem emptyWire : sourceData (req 41 1) (input 0) = [0] := by decide +kernel
theorem prefix128 : (sourceData (req 170 1) (input 128)).take 3 = [0x80,0x01,0x5a] := by decide +kernel
end Norito.Release.PreparedFrame.Controls
''',search)
    endpoints = ['PreparedFrame', 'PreparedFrameControls']
    resolved = closure([stage/(name+'.olean') for name in endpoints],search,artifact_roots=search)
    used = {name:identity for name,identity in resolved.items() if name not in endpoints}
    require('FrameSuccessCrc' in used and 'PreparedSeal' in used, 'missing a linked proof endpoint')
    assert_objects({name:bound[name] for name in used},used)
    result = dict(theorem='Norito.Release.PreparedFrame.outcome',
                  admission_theorem='Norito.Release.PreparedFrame.admittedSource',proof_directory=stage.name,
                  frame_receipt_sha256=sha(frame_file.read_bytes()), prepared_receipt_sha256=sha(prepared_file.read_bytes()),
                  proof_sha256=proof,control_sha256=controls,image_sha256=image,signed=source,
                  shared_modules=sorted(set(checked) & set(frame['compiled_modules'])),
                  input_modules=len(bound),compiled_modules=resolved,
                  stale_module_control=stale_archive_control(stage,search),
                  domain='All stored lengths, alignments and output capacities on disjoint, mapped, nonwrapping '
                         'ABI loans with a 16-byte schema and isolated private memory. An admitted input requires '
                         'the normal execution of the linked CRC helper on the actual payload.')
    write_json(stage/'prepared-frame.json', result)
    write_json(out/'prepared-frame.json', result)
    return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('public','text','start','seal','prepared','frame','out'):
        parser.add_argument(name,type=Path)
    args=parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    print(run(args.public,args.text,args.start,args.seal,args.prepared,args.frame,args.out)['theorem'])
