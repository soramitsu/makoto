"""Check SP and GPR writebacks for the exact functions used by physical return traces."""
from pathlib import Path

from release.acyclic_progress import compile_module

HERE = Path(__file__).resolve().parent


def check(out, paths, count):
    model = compile_module(out, 'StoreWriteback', (HERE / 'store_writeback.lean.inc').read_text(), paths)
    lines = ['import PhysicalCalls', 'import StoreWriteback', 'namespace Norito.Release.WritebackImage',
             'open Norito.Native.Flow Norito.Release.LinkCandidate Norito.Release.PhysicalCalls',
             'open Norito.Release.CallFrames Norito.Release.StoreWriteback',
             'set_option maxRecDepth 65536', 'set_option maxHeartbeats 16000000',
             'def safe (f : Routine) := f.code.all (fun x => checkedWord x.2) = true']
    for i in range(count):
        lines.append(f'theorem routine{i} : safe f{i} := by unfold safe; decide +kernel')
    packed = ','.join(f'⟨f{i},routine{i}⟩' for i in range(count))
    lines.extend([f'def checked : List {{f : Routine // safe f}} := [{packed}]',
                  'theorem same : frames.map Entry.f = checked.map Subtype.val := rfl',
                  'theorem atStore {a : Entry env} (own : inImage a) (fetch : (pc,w) ∈ a.f.code) :',
                  '    checkedWord w = true := by',
                  '  have member : a.f ∈ frames.map Entry.f := List.mem_map_of_mem own',
                  '  rw [same] at member',
                  '  obtain ⟨row,_,eq⟩ := List.mem_map.mp member',
                  '  rw [←eq] at fetch',
                  '  exact List.all_eq_true.mp row.property (pc,w) fetch',
                  '#print axioms atStore', 'end Norito.Release.WritebackImage'])
    image = compile_module(out, 'WritebackImage', '\n'.join(lines)+'\n', paths)
    step = compile_module(out, 'LinkedStoreStep', (HERE / 'linked_store_step.lean.inc').read_text(), paths)
    return dict(model_sha256=model, image_proof_sha256=image, step_proof_sha256=step, entries=count)
