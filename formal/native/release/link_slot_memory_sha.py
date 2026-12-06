"""Check every SHA compressor store against its state loan or private stack."""
from concurrent.futures import ThreadPoolExecutor
import argparse
import json
import os
import subprocess
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from flow import PIN, signed, words
from macho import Image, require
from norito import sha, write_json
from release.acyclic_progress import compile_module
from release.link_slot_memory import proposed_kind
from release.link_slot_memory_sha_trace import certificates


def decoded_literals(insns, width, out, paths):
    """Materialize constructor terms for fast reduction. The kernel then checks the
    entire array against the raw instruction decoder before using any checkpoint."""
    producer = out/f'DecodeCompressor{width}.lean'
    producer.write_text(f"""import ShaSlot
open Norito.Release.ShaSlot
deriving instance Repr for Change, Op
def main : IO Unit := do
  let raw : List Nat := {insns}
  for (w,i) in raw.zipIdx do
    let some op := decodeOp i w | throw (IO.userError "unsupported compressor instruction")
    IO.println ((repr op).pretty 65536)
""")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,paths)))
    reply = subprocess.run(['lean', '-j1', '-DwarningAsError=true', '--run', producer],
                           cwd=PIN, env=env, capture_output=True, text=True, check=True)
    literals = reply.stdout.splitlines()
    require(len(literals) == len(insns) and all(line.startswith('{ change := ') for line in literals),
            'unexpected compressor witness syntax')
    return ',\n'.join(literals)


def prove_entry(item, out, paths):
    module, start, code = item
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
    projected = decoded_literals(insns, width, out, paths)
    header = f'''open Norito.Release.ShaSlot Norito.Release.StoreEffects
namespace {prefix}
set_option maxRecDepth 100000
set_option maxHeartbeats 0
'''
    source = 'import ShaSegments\nimport ShaPath\n'+header+f'''def insns : Array Nat := #{insns}
def lift (ws : Array Nat) := (ws.toList.zipIdx.mapM (fun (w,i) => decodeOp i w)).map List.toArray
def missing : Op := ⟨.forget [],.ret,none⟩
def program : Array Op := #[{projected}]
theorem decoded : lift insns = some program := by decide +kernel
def changed := program.set! {commit} ((decodeOp {commit} {candidate}).getD missing)
theorem changedDecoded : lift (insns.set! {commit} {candidate}) = some changed := by decide +kernel
'''
    cuts, checks, joins = certificates(insns, commit, steps, width)
    base = prefix+'Base'
    modules = {base:compile_module(out, base, source+'\n'.join(cuts)+f'\nend {prefix}\n', paths)}

    def certify_chunk(first):
        name = f'{prefix}Part{first//14}'
        decls = '\n'.join(checks[first:first+14])
        text = f'import {base}\n'+header+decls+f'\nend {prefix}\n'
        return name,compile_module(out, name, text, paths)

    # Limiting each module also bounds the amount of proof code in one Lean process.
    with ThreadPoolExecutor(max_workers=2) as pool:
        parts = dict(pool.map(certify_chunk, range(0,len(checks),14)))
    modules.update(parts)
    imports = '\n'.join('import '+name for name in parts)
    source = imports+'\n'+header+'\n'.join(joins)+f'''
theorem complete : check program {width} {steps} entry = true := by rw [start]; exact good0
theorem allStores {{s o st}} (reachable : Reaches program entry s) (fetched : program[s.pc]? = some o)
    (stored : o.store = some st) : fits {width} s.regs st = true := by
  obtain ⟨_,ok⟩ := allSteps complete reachable
  simpa [stored] using current ok fetched
theorem preservesSpill {{loaded input ctrl now o s}} (loadedWords : lift insns = some loaded) (state stack top : Nat)
    (base : input 0 = BitVec.ofNat 64 state) (sp : input 31 = BitVec.ofNat 64 stack)
    (path : PhysicalPath loaded input ctrl now) (fetch : loaded[now.pc]? = some o)
    (stored : o.store = some s) (stackBelow : stack ≤ top-8) (stackMapped : stack ≤ 2^64)
    (stateMapped : state+{width} ≤ 2^64) (privateMapped : {320 if sha256 else 704} ≤ stack)
    (separate : state+{width} ≤ top-8 ∨ top ≤ state) (vec : Nat → BitVec 128)
    (m : Norito.Release.Guards.Memory) (p : W) (lo : top-8 ≤ p.toNat) (hi : p.toNat < top) :
    execute s now.reg vec (now.reg 31) m p = m p :=
  by
    have eq : loaded = program := Option.some.inj (loadedWords.symm.trans decoded)
    subst loaded
    exact nativeSaved complete state stack top base sp path fetch stored stackBelow stackMapped
      stateMapped privateMapped separate vec m p lo hi
#print axioms preservesSpill
theorem changedStillDecodes : changed.size = program.size ∧ 0 < changed.size := by decide +kernel
theorem changedRejected : check changed {width} {steps} entry = false := by rw [start]; exact bad0
#print axioms allStores
#print axioms changedRejected
end {prefix}
'''
    proof = compile_module(out, prefix, source, paths)
    return module + '::compress', dict(start=start, machine_sha256=sha(code), steps=steps,
        indirect_store_pcs=[start+4*i for i in indirect], state_bytes=width,
        private_stack_bytes=320 if sha256 else 704, theorem=prefix+'.preservesSpill',
        rejected_state_store_pc=start+4*commit, source_sha256=proof, checkpoint_modules=modules)


def byte_controls(image, entries, out, paths):
    """The altered STPs lose a state write and overwrite the same byte of the message."""
    source = ['import StoreEffects', 'open Norito.Release.StoreEffects', 'namespace ShaMutationBytes',
              '''def cell (word : Nat) (p : W) : Option (BitVec 8) := do
  let some s ← decode word | none
  let r (i : Nat) : W := if i=0 then 4096 else if i=1 then 8192 else 85
  return execute s r (fun _ => 0) 16384 (fun _ => 0) p''']
    for name, row in sorted(entries.items()):
        pc = row['rejected_state_store_pc']
        offset = pc-row['start']
        code = image._function_bytes(row['start'])
        require(0 <= offset <= len(code)-4 and offset % 4 == 0, 'invalid SHA mutation offset')
        old = int.from_bytes(code[offset:offset+4], 'little')
        new = old | (1 << 5)
        module = name.split('::')[0]
        source.append(f'theorem {module}Bytes : cell {old} 4096 = some 85 ∧ cell {old} 8192 = some 0 ∧ '
                      f'cell {new} 4096 = some 0 ∧ cell {new} 8192 = some 85 := by decide +kernel')
    source.append('end ShaMutationBytes')
    return compile_module(out, 'ShaMutationBytes', '\n'.join(source)+'\n', paths)


def certify(image, core_path, dependencies, out):
    out = out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    paths = [out, dependencies.resolve()]
    model_files = {
        'FixedRounds': 'FixedRounds.lean.inc',
        'StoreEffects': 'store_effects.lean.inc',
        'ShaSlot': 'link_slot_memory_sha.lean.inc',
        'ShaSlotAddress': 'link_slot_memory_sha_address.lean.inc',
        'ShaRegs': 'link_slot_memory_sha_regs.lean.inc',
        'ShaPath': 'link_slot_memory_sha_path.lean.inc',
        'ShaSegments': 'link_slot_memory_sha_segments.lean.inc',
    }
    models = {mod: compile_module(out, mod, (HERE / src).read_text(), paths)
              for mod, src in model_files.items()}
    raw = core_path.read_bytes()
    core = json.loads(raw)
    selected = [(fn['module'], start, code) for fid,(start,code) in image.core_entries(core).items()
                if (fn := core['fns'][fid]['name'])['module'] in ('sha2','sha512') and fn['name'] == 'compress']
    with ThreadPoolExecutor(max_workers=2) as pool:
        entries = dict(pool.map(lambda item: prove_entry(item, out, paths), selected))
    require(len(entries) == 2, 'missing SHA compression body')
    for row in entries.values():
        models.update(row['checkpoint_modules'])
    models['ShaMutationBytes'] = byte_controls(image, entries, out, paths)
    result = dict(image_sha256=sha(image.data),core_sha256=sha(raw),models=models,entries=entries)
    write_json(out/'link-slot-sha.json',result)
    return result


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    for arg in ('image','core','direct','out'):
        cli.add_argument(arg,type=Path)
    args = cli.parse_args()
    print(certify(Image(args.image), args.core, args.direct, args.out)['entries'])
