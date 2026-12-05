"""Join physical UTF-8 assignment and the compact frame on the same caller heap."""
import argparse
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from flow import PIN
from macho import require
from norito import sha, write_json
from release.acyclic_progress import compile_module
from release.frame_success_imports import validated_imports
from release.module_identity import assert_objects, closure, stale_archive_control
from release.prepared_frame import merge_imports
from release.string_results import archived


def checked_generation(report, root, paths, names):
    roots = [root / (name + '.olean') for name in names]
    modules = closure(roots, paths, artifact_roots=paths)
    assert_objects(report['compiled_modules'], modules)
    return modules


def run(assignment_file, prepared_file, frame_imports_file, out):
    assignment, assign_dir = archived(assignment_file)
    prepared, prepared_dir = archived(prepared_file)
    require(assignment['signed'] == prepared['signed'] and
            assignment['image_sha256'] == prepared['image_sha256'], 'different assignment and frame inputs')
    require(prepared['frame_receipt_sha256'] == sha(frame_imports_file.read_bytes()),
            'the prepared proof refers to different frame imports')
    require(prepared['theorem'] == 'Norito.Release.PreparedFrame.outcome' and
            assignment['theorem'] == 'Norito.Release.TextAssignResult.verified', 'unexpected proof endpoints')
    support = PIN / '.lake/build/lib/lean'
    frame_paths = [prepared_dir, prepared_dir/'imports', support]
    frame_modules = checked_generation(prepared, prepared_dir, frame_paths, ['PreparedFrame', 'PreparedFrameControls'])
    require(sha((HERE/'prepared_frame.lean.inc').read_bytes()) == prepared['proof_sha256'] ==
            frame_modules['PreparedFrame']['source_sha256'], 'changed prepared frame theorem text')
    # The assignment and prepared frame generations share the identical UTF-8 and heap modules.
    assign_paths = [assign_dir, prepared_dir/'imports', support]
    assign_modules = checked_generation(assignment, assign_dir, assign_paths, ['TextAssignResult', 'TextAssignControl'])
    require(assignment['proof_sha256'] == assign_modules['TextAssignResult']['source_sha256'],
            'changed assignment theorem text')
    out.mkdir(exist_ok=True, parents=True)
    stage = Path(tempfile.mkdtemp(prefix='proofs-', dir=out.resolve()))
    imports = stage/'imports'
    bound = merge_imports(imports, [(frame_modules, frame_paths), (assign_modules, assign_paths)])
    search = [stage, imports, support]
    # The frame argument checks the separately archived reflected SAT evidence.
    validated_imports(frame_imports_file, paths=frame_paths)
    proof = compile_module(stage, 'PreparedAssign', (HERE/'prepared_assign.lean.inc').read_text(), search)
    controls = compile_module(stage, 'PreparedAssignControls', '''import PreparedAssign
namespace Norito.Release.PreparedAssign.Controls
open SpanHeap
-- Slice descriptor at zero, input at 64, two UTF-8 code units.
def heap (last : Byte) (p : Nat) : Byte :=
  if p=0 then 64 else if p=8 then 2 else if p=64 then 0xc3 else if p=65 then last else 0
theorem inputBytes : originalData (heap 0xa9) 0 = [2,0xc3,0xa9] := by decide +kernel
theorem changedInput : originalData (heap 0xa9) 0 ≠ originalData (heap 0xa8) 0 := by decide +kernel
end Norito.Release.PreparedAssign.Controls
''', search)
    endpoints = ['PreparedAssign','PreparedAssignControls']
    resolved = closure([stage/(name+'.olean') for name in endpoints], search, artifact_roots=search)
    used = {k:v for k,v in resolved.items() if k not in endpoints}
    require('TextAssignResult' in used and 'PreparedFrame' in used, 'one verified caller missing')
    assert_objects({k:bound[k] for k in used}, used)
    result = dict(theorem='Norito.Release.PreparedAssign.encoded', assignment='Norito.Release.PreparedAssign.assigned',
                  proof_directory=stage.name, image_sha256=prepared['image_sha256'], signed=prepared['signed'],
                  assignment_receipt_sha256=sha(assignment_file.read_bytes()),
                  prepared_receipt_sha256=sha(prepared_file.read_bytes()), frame_imports_sha256=sha(frame_imports_file.read_bytes()),
                  proof_sha256=proof, control_sha256=controls, compiled_modules=resolved,
                  shared_modules=sorted(frame_modules.keys() & assign_modules.keys()),
                  stale_module_control=stale_archive_control(stage,search),
                  domain='Mapped, disjoint mutable Text and assignment input/descriptor, mapped output and schema '
                         'disjoint from the Text and each other, private stack, returning Darwin memcpy and normal '
                         'linked CRC execution on fitting inputs. The public encoder receives the successful '
                         'assignment heap and the identical Text pointer.')
    write_json(stage/'prepared-assign.json',result)
    write_json(out/'prepared-assign.json',result)
    return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('assignment','prepared','frame_imports','out'):
        parser.add_argument(name,type=Path)
    args = parser.parse_args()
    print(run(args.assignment,args.prepared,args.frame_imports,args.out)['theorem'])
