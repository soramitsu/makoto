"""Connect fixed-size callee footprints to the actual BLs in the linked return trace."""
import json
from pathlib import Path

from macho import require
from norito import sha, write_json
from release.acyclic_progress import compile_module

HERE = Path(__file__).resolve().parent


def run(slots, progress, guards):
    physical = progress/'physical-returns'
    calls = slots/'calls-complete'
    joint = calls/'joint'
    out = slots/'physical-call-windows'
    out.mkdir(exist_ok=True)
    proof = json.loads((physical/'physical-returns.json').read_bytes())
    abi = json.loads((calls/'link-slot-call-loans.json').read_bytes())
    coverage = json.loads((joint/'call-footprints.json').read_bytes())
    require(proof['image_sha256'] == abi['image_sha256'] == coverage['image_sha256'] and
            coverage['source_receipt_sha256'] == sha((calls/'link-slot-call-loans.json').read_bytes()) and
            coverage['proof_sha256'] == sha((joint/'AllCallLoans.lean').read_bytes()),
            'different native image or ABI argument proof')
    inputs = {}
    for name, expected in proof['inputs'].items():
        files = [p for p in sorted(progress.glob('*/'+name)) if sha(p.read_bytes()) == expected]
        require(files, 'missing physical return dependency '+name)
        inputs[name] = files[0]
    reg = inputs['link-register.json']
    routines = json.loads(reg.read_bytes())['routines']
    index = {row['start']:i for i,row in enumerate(routines)}
    paths = [out, physical, inputs['call-frames.json'].parent, inputs['link-pairs.json'].parent,
             reg.parent, guards/'update', joint, calls, slots/'arguments-complete', slots/'direct-qualified']
    model = compile_module(out, 'PhysicalCallLoans', (HERE/'physical_call_loans.lean.inc').read_text(), paths)
    lines = ['import PhysicalCallLoans', 'open Norito.Release.PhysicalCalls Norito.Release.PhysicalCallLoans',
             'open SlotArgumentImage', 'set_option maxRecDepth 65536']
    for row in abi['routines']:
        start = row['start']
        lines.extend([f'namespace Calls{start}',
                      f'theorem linkedBytes : Contract e{index[start]} f owns inputSize parentSize loans :=',
                      '  observed initial edges certified allFixed rfl', '#print axioms linkedBytes', f'end Calls{start}'])
    linked = compile_module(out, 'LinkedCallWindows', '\n'.join(lines)+'\n', paths)
    result = dict(image_sha256=proof['image_sha256'], core_sha256=abi['core_sha256'],
                  model_sha256=model, linked_proof_sha256=linked, call_sites=coverage['call_sites'],
                  fixed_abi_arguments=coverage['arguments'], calls_with_multiple_loans=coverage['calls_with_multiple_loans'],
                  physical_returns_sha256=sha((physical/'physical-returns.json').read_bytes()),
                  call_footprints_sha256=sha((joint/'call-footprints.json').read_bytes()))
    write_json(out/'physical-call-loans.json', result)
    return result
