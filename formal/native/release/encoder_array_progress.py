"""Verify the linked encoder array writer, its register handoff, and its complete payload call."""

import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from arrays import bind
from flow import words
from macho import Image, require
from norito import sha, write_json
from release.acyclic_progress import compile_module, get_report


def run(image, core, out, payload):
    out, payload = out.resolve(), payload.resolve()
    out.mkdir(parents=True, exist_ok=True)
    ids = bind(core)
    entries = image.core_entries(core)
    start, raw = entries[ids['encoder', 'write_array']]
    target, callee = entries[ids['payload', 'write_array']]
    child = get_report(payload, 'array-write-progress.json', sha(image.data))
    require(child['entry'] == 'payload::write_array' and child['pc'] == target
            and child['machine_sha256'] == sha(callee)
            and child['proof_sha256'] == sha((payload/'ArrayWriteProgress.lean').read_bytes())
            and child['olean_sha256'] == sha((payload/'ArrayWriteProgress.olean').read_bytes()),
            'array payload proof does not match this linked target')
    ins = words(raw)
    calls = [i for i, w in enumerate(ins) if w >> 26 == 37]
    require(len(calls) == 1, 'expected one statically linked array payload call')
    site, = calls
    # Turn MOV x3,sp at the handoff into MOV x3,sp+16. This passes the output
    # descriptor in both positions on a reachable one-byte array.
    offset = site - 1
    require(ins[offset] == 0x910003e3, 'array input descriptor setup changed')
    model = (HERE/'encoder_array_progress.lean.inc').read_text()
    module = model + f"""
namespace Norito.Release.EncoderArray
open Norito.Release.ArrayWriteProgress
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
set_option autoImplicit false

def wrapper : Array Nat := #{ins}
def pc := {start}
def childPC := {target}

theorem covered (f : Flags) : certified wrapper pc childPC f = true := by
  rcases f with ⟨l,failed,marked,empty,ok⟩
  cases l <;> cases failed <;> cases marked <;> cases empty <;> cases ok <;> decide +kernel

/-- The caller supplies the exact payload arguments in the two private
    descriptors and X1/X2, then consumes its checked result tag and cursor. -/
inductive FullReturn (a : Args) (failed marked : Bool) : Nat → Prop where
  | beforeCall {{n result}}
      (ret : execute wrapper pc childPC (passed a failed marked) 50 (initial (passed a failed marked)) = some (n,result))
      (postcondition : result = post (passed a failed marked)) (skipped : result.calls = 0) : FullReturn a failed marked n
  | afterCall {{n m result}}
      (ret : execute wrapper pc childPC (passed a failed marked) 50 (initial (passed a failed marked)) = some (n,result))
      (postcondition : result = post (passed a failed marked)) (called : result.calls = 1)
      (effects : allEffects) (callee : NativeRuns linked .direct a .entry m (expected a)) : FullReturn a failed marked (n+m)

theorem nativeFinishes (a : Args) (failed marked : Bool) :
    ∃ cost, FullReturn a failed marked cost ∧ cost ≤ 50*a.count.toNat+91 := by
  let f := passed a failed marked
  have h := covered f
  unfold certified at h
  cases walk : execute wrapper pc childPC f 50 (initial f) with
  | none => simp [walk] at h
  | some pair =>
    obtain ⟨n,result⟩ := pair
    simp only [walk,Option.map_some,Option.getD_some,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨_,bound⟩,done_⟩ := h
    by_cases shut : failed = true
    ·
      have skipped : result.calls = 0 := by rw [done_]; simp [f,post,passed,shut]
      exact ⟨n,.beforeCall walk done_ skipped,by omega⟩
    · have open_ : failed = false := by cases failed <;> simp_all
      have called : result.calls = 1 := by rw [done_]; simp [f,post,passed,open_]; split <;> rfl
      obtain ⟨_,effects,m,callee,limit⟩ := Norito.Release.ArrayWriteProgress.nativeFinishes a
      exact ⟨n+m,.afterCall walk done_ called effects callee,by omega⟩

private def witness : Args := ⟨.dense,0,1,1,fun _ => 37⟩
def bad := wrapper.set! {offset} 0x910043e3
theorem wrongInputRejected :
    execute bad pc childPC (passed witness false false) 50 (initial (passed witness false false)) = none := by decide +kernel
theorem callerSkipsRejectedHandoff :
    certified bad pc childPC (passed witness true false) = true := by decide +kernel
end Norito.Release.EncoderArray
open Lean in
run_cmd do
  for n in [``Norito.Release.EncoderArray.nativeFinishes, ``Norito.Release.EncoderArray.wrongInputRejected] do
    for ax in ← collectAxioms n do
      unless [``propext, ``Quot.sound, ``Classical.choice].contains ax do throwError "unexpected axiom {{ax}}"
#print axioms Norito.Release.EncoderArray.nativeFinishes
"""
    proof = compile_module(out, 'EncoderArray', module, [out,payload])
    report = dict(image_sha256=sha(image.data), entry='encoder::write_array', pc=start,
                  words=len(ins), callee=target, call_site=start+4*site, machine_sha256=sha(raw),
                  mutation=dict(pc=start+4*offset, original=ins[offset], changed=0x910043e3),
                  payload_proof_sha256=child['proof_sha256'], proof_sha256=proof,
                  olean_sha256=sha((out/'EncoderArray.olean').read_bytes()),
                  theorem='Norito.Release.EncoderArray.nativeFinishes',
                  instruction_bound='50*input_count+91', uniform=50*(2**64-1)+91,
                  domain='Typed mutable Writer, valid disjoint output and input loans, all 64-bit cursors, capacities and counts, 64 bytes of caller stack and 32 bytes of callee stack.')
    write_json(out/'encoder-array-progress.json',report)
    return report


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ('image','core','out','payload'):
        parser.add_argument(arg,type=Path)
    args = parser.parse_args()
    print(run(Image(args.image),json.loads(args.core.read_bytes()),args.out,args.payload)['theorem'])
