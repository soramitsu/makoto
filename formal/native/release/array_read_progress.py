"""Replay native progress of the complete strided array reader and a reachable loop mutation."""

import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from flow import words
from macho import Image, require
from norito import sha, write_json
from release.acyclic_progress import compile_module
from release.container_arrays import read_paths
from utf8 import Routine

CORE_SHA256 = '20ac1bcc0fa60c2a9a69c7efa0dc7310faa7cf0098e20b49356b7b87e8f527b2'


def named_core(core, node):
    """Resolve Core's positional function and specification references before hashing."""
    if isinstance(node, list):
        return [named_core(core, item) for item in node]
    if not isinstance(node, dict):
        return node
    if set(node) == {'Fn'} and isinstance(node['Fn'], int):
        return {'Fn': core['fns'][node['Fn']]['name']}
    if set(node) == {'Call'} and isinstance(node['Call'], list) and isinstance(node['Call'][0], int):
        target, arguments = node['Call']
        return {'Call': [core['spec_fns'][target]['name'], named_core(core, arguments)]}
    return {key: named_core(core, value) for key, value in node.items()}


def run(image, core, out):
    subset = [f for f in core['fns'] if f['name']['module'] == 'payload'
              and f['name']['name'] in ('get_le', 'array_stride', 'read_array')]
    types = [t for t in core['types'] if any(t.get(k, {}).get('name', {}).get('name') in ('Layout', 'Option')
                                              for k in ('Enum', 'Struct'))]
    digest = sha(json.dumps([subset, types], sort_keys=True, separators=(',', ':')).encode())
    named_digest = sha(json.dumps(named_core(core, [subset, types]), sort_keys=True, separators=(',', ':')).encode())
    require(named_digest == CORE_SHA256, 'linked Core array reader, stride, or header contract changed')
    fid, = (i for i, f in enumerate(core['fns']) if f['name'] == {'module': 'payload', 'name': 'read_array'})
    base, code = image.core_entries(core)[fid]
    ins = words(code)
    routine = Routine(base, code)
    lanes = read_paths(routine)
    # Complete the original audited direct-address path with the two unsigned
    # division/remainder paths. On typed, in-range slices these are unreachable.
    routine.fixed(0xc4, [0x9ace0802, 0x9b0e8040, 0x17fffff4])
    routine.fixed(0x118, [0x9acb090e, 0x9b0ba1ce, 0x17fffff6])
    require(len(ins) == 76 and routine.seen == set(range(0, 304, 4)), 'array instruction coverage changed')
    require(lanes == [list(range(8)), [0], []], 'unexpected header layout')
    out = Path(out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    mutant = ins.copy()
    mutant[69] &= ~(0x7ffff << 5)
    code_hash = sha(code)
    # Each canonical word was matched above against its audited instruction.
    # The kernel also reconstructs every relative branch, member PC and cost
    # in every arm used by the quantified finite termination derivation.
    source = (HERE/'array_read_progress.lean.inc').read_text() + (HERE/'array_read_progress_machine.lean.inc').read_text()
    source += f'''
namespace Norito.Release.ArrayReadProgress
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

def linked : Array Nat := #{ins}
def mutation : Array Nat := linked.set! 69 {mutant[69]}

def decode (ws : Array Nat) : Option CopyBranch := do
  guard (ws.size == 76 && ws.set! 69 {ins[69]} == linked)
  let mode ← match ws[69]? with
    | some {ins[69]} => some CopyBranch.direct
    | some {mutant[69]} => some CopyBranch.self
    | _ => none
  guard (qualified ws mode)
  return mode

theorem decoded : decode linked = some .direct := by decide +kernel
theorem changed : decode mutation = some .self := by decide +kernel

theorem nativeTrace (a : Args) (s : State) : ∃ arm ∈ arms .direct,
    arm.indices.head? = some s.pc ∧ arm.destination = (step .direct a s).dest ∧
    arm.indices.length = (step .direct a s).cost ∧ follows linked arm.destination arm.indices = true := by
  have checked : qualified linked .direct = true := by decide +kernel
  obtain ⟨row,mem,test⟩ := List.any_eq_true.mp (stepCertified .direct a s)
  have path := List.all_eq_true.mp checked row mem
  simp only [Bool.and_eq_true,beq_iff_eq] at test path
  exact ⟨row,mem,test.1.1,test.1.2,path.1.2.trans test.2,path.2⟩

def uniform := 123*(2^64-1)+37

theorem nativeFinishes (a : Args) : decode linked = some .direct ∧
    ∃ n v, Runs .direct a .entry n v ∧ n ≤ cap a ∧ n ≤ uniform := by
  obtain ⟨n,v,run,le⟩ := entry a
  have fit := a.count.isLt
  exact ⟨decoded,n,v,run,le,by unfold cap at le; unfold uniform; omega⟩

theorem mutationFromEntry {{n v}} : ¬Runs .self witness .entry n v := by
  intro r
  cases r with
  | ret h => rw [reachesMutation.1] at h; contradiction
  | more h r =>
    rw [reachesMutation.1] at h; cases h
    cases r with
    | ret h => rw [reachesMutation.2.1] at h; contradiction
    | more h r =>
      rw [reachesMutation.2.1] at h; cases h
      cases r with
      | ret h => rw [reachesMutation.2.2.1] at h; contradiction
      | more h r =>
        rw [reachesMutation.2.2.1] at h; cases h
        exact mutationNeverReturns r

end Norito.Release.ArrayReadProgress
open Lean Norito.Release.ArrayReadProgress in
run_cmd do
  for n in [``nativeFinishes,``stepCertified,``headerAddressInRange,``copyAddressInRange,``nativeTrace,``changed,``mutationFromEntry] do
    for a in ← collectAxioms n do
      unless [``propext,``Quot.sound,``Classical.choice].contains a do throwError "unexpected dependency {{a}}"
#print axioms Norito.Release.ArrayReadProgress.nativeFinishes
#print axioms Norito.Release.ArrayReadProgress.mutationFromEntry
'''
    proof = compile_module(out, 'ArrayReadProgress', source, [out])
    report = dict(image_sha256=sha(image.data), core_routine_sha256=digest,
                  entry='payload::read_array', pc=base, words=len(ins), machine_sha256=code_hash,
                  proof_sha256=proof, olean_sha256=sha((out/'ArrayReadProgress.olean').read_bytes()),
                  bound='123*output_count+37', uniform=123*(2**64-1)+37,
                  strides=[9, 2, 1], loop_backedges=[base+0xc0, base+0xe0, base+0x114],
                  mutation={'pc': base+0x114, 'original': ins[69], 'replacement': mutant[69],
                            'case': 'Dense, start=0, stop=input_len=output_count=1'},
                  theorem='Norito.Release.ArrayReadProgress.nativeFinishes',
                  domain='All typed Fixed/Compact/Dense inputs, arbitrary u64 start/end/input length/output count, '
                         'arbitrary immutable input bytes; valid disjoint slice descriptors and storage with normal ARM64 memory and return ABI.')
    write_json(out/'array-read-progress.json', report)
    return report


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    for key in ('image','core','out'):
        p.add_argument('--'+key, required=True, type=Path)
    args = p.parse_args()
    print(run(Image(args.image), json.loads(args.core.read_bytes()), args.out)['theorem'])
