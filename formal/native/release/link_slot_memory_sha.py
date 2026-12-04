"""Check every SHA compressor store against its state loan or private stack."""
import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from flow import signed, words
from macho import Image, require
from norito import sha, write_json
from release.acyclic_progress import compile_module
from release.link_slot_memory import proposed_kind
from release.link_slot_memory_sha_trace import certificates


def certify(image, core_path, dependencies, out):
    out = out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    paths = [out, dependencies.resolve()]
    model_files = {
        'FixedRounds': 'FixedRounds.lean.inc',
        'StoreEffects': 'store_effects.lean.inc',
        'ShaSlot': 'link_slot_memory_sha.lean.inc',
        'ShaSlotAddress': 'link_slot_memory_sha_address.lean.inc',
        'ShaSegments': 'link_slot_memory_sha_segments.lean.inc',
    }
    models = {mod: compile_module(out, mod, (HERE / src).read_text(), paths)
              for mod, src in model_files.items()}
    raw = core_path.read_bytes()
    core = json.loads(raw)
    entries = {}
    for fid, (start, code) in image.core_entries(core).items():
        name = core['fns'][fid]['name']
        module = name['module']
        if module not in ('sha2','sha512') or name['name'] != 'compress':
            continue
        sha256 = module == 'sha2'
        width = 32 if sha256 else 64
        loop_counts = (48,64) if sha256 else (128,64,80)
        insns = words(code)
        branches = [signed(w >> 5 & 0x7ffff, 19) for w in insns if w & 0xff00001f == 0x54000001]
        require(len(branches) == len(loop_counts) and max(branches) < 0, 'unexpected SHA control flow')
        steps = len(insns) + sum((1-d)*(n-1) for d,n in zip(branches, loop_counts))
        indirect = [i for i,w in enumerate(insns) if proposed_kind(w) == 'indirect']
        # Retarget the first state STP to the incoming message register. The kernel
        # must observe a live unclassified destination during the complete execution.
        commit = next(i for i in indirect if (insns[i] >> 5 & 31) == 0)
        candidate = insns[commit] | (1 << 5)
        prefix = 'ShaSlot' + str(width)
        source = f'''import ShaSegments
import ShaSlotAddress
open Norito.Release.ShaSlot
namespace {prefix}
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def insns : Array Nat := #{insns}
def lift (ws : Array Nat) := (ws.toList.zipIdx.mapM (fun (w,i) => decodeOp i w)).map List.toArray
def program := (lift insns).getD #[]
def changed := (lift (insns.set! {commit} {candidate})).getD #[]
{certificates(insns, commit, steps, width)}
theorem complete : check program {width} {steps} entry = true := by rw [start]; exact good0
theorem allStores {{s o st}} (reachable : Reaches program entry s) (fetched : program[s.pc]? = some o)
    (stored : o.store = some st) : fits {width} s.regs st = true := by
  obtain ⟨_,ok⟩ := allSteps complete reachable
  simpa [stored] using current ok fetched
theorem changedStillDecodes : changed.size = program.size ∧ 0 < changed.size := by decide +kernel
theorem changedRejected : check changed {width} {steps} entry = false := by rw [start]; exact bad0
#print axioms allStores
#print axioms changedRejected
end {prefix}
'''
        proof = compile_module(out, prefix, source, paths)
        entries[module + '::compress'] = dict(start=start, machine_sha256=sha(code), steps=steps,
            indirect_store_pcs=[start+4*i for i in indirect], state_bytes=width,
            rejected_state_store_pc=start+4*commit, source_sha256=proof)
    require(len(entries) == 2, 'missing SHA compression body')
    result = dict(image_sha256=sha(image.data),core_sha256=sha(raw),models=models,entries=entries)
    write_json(out/'link-slot-sha.json',result)
    return result


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    for arg in ('image','core','direct','out'):
        cli.add_argument(arg,type=Path)
    args = cli.parse_args()
    print(certify(Image(args.image), args.core, args.direct, args.out)['entries'])
