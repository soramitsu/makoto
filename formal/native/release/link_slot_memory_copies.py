"""Protect saved return addresses across the disjoint native copy and Text assignment paths."""
import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import text_copy
import text_object
from flow import PIN, linkage, words
from macho import Image, require
from norito import sha, write_json
from release.acyclic_progress import compile_module
from release.link_slot_memory import proposed_kind
from utf8 import Routine


def copy_proof(image, core, full, out):
    out.mkdir(parents=True, exist_ok=True)
    checked = text_copy.run(image, core, out, full_source=full)
    entry, data = image.core_entries(core)[checked['id']]
    code = words(data)
    imports, _ = linkage(image)
    source = ['import CopyCandidate', 'open Makoto.NativeLoops.Suffix', 'set_option linter.unusedVariables false']
    reached = set()
    for positive in (False, True):
        label = 'nonzero' if positive else 'zero'
        decls, goals, seen, effect = text_copy.trace(code, entry, imports, positive, full_source=full)
        reached.update(entry+4*i for i in seen)
        native = f'(move m {effect[1]} {effect[0]} {effect[2]})' if effect else 'm'
        binders = f'''theorem {label}Slot (m : Nat → UInt8) (out outLen atByte src srcLen n top i : Nat)
    (validOut : out+outLen < W) (validSrc : src+srcLen < W)
    (within : atByte ≤ outLen) (fits : n ≤ outLen-atByte) (reads : n ≤ srcLen)
    (disjoint : src+n ≤ out+atByte ∨ out+atByte+n ≤ src)
    (count : {'0 < n' if positive else 'n = 0'})
    (loan : out+outLen ≤ top-8 ∨ top ≤ out) (lo : top-8 ≤ i) (hi : i < top) :'''
        source.extend([binders,*decls, f'  {native} i = m i := by'])
        if not positive:
            source.append('  rfl')
            continue
        # The final three equations of nonzero are the actual BL argument registers.
        facts = ','.join(['_']*(len(goals)-3) + ['actualDst','actualSrc','actualCount'])
        source.extend(['  have guards := nonzero out outLen atByte src srcLen n validOut validSrc within fits reads disjoint count',
                       '  dsimp only at guards ⊢',
                       f'  obtain ⟨{facts}⟩ := guards',
                       '  unfold move',
                       '  split',
                       '  · rename_i overlap; omega',
                       '  · rfl'])
    source += ['#print axioms nonzeroSlot', '#print axioms zeroSlot']
    proof = compile_module(out, 'CopySlot', '\n'.join(source)+'\n', [out,PIN/'.lake/build/lib/lean'])
    all_stores = {entry+4*i for i,w in enumerate(code) if proposed_kind(w)=='indirect'}
    require(not all_stores & reached, 'source-valid copy reached a scalar fallback store')
    return dict(start=entry, proof_sha256=proof, reaches=sorted(reached), indirect_store_pcs=sorted(all_stores),
                domain=checked['domain'], external='Darwin memcpy writes its requested range')


def assign_proof(image, core, out):
    out.mkdir(parents=True, exist_ok=True)
    text_object.run(image, core, out, release=True)
    fns = {tuple(f['name'][k] for k in ('module','name')):i for i,f in enumerate(core['fns'])}
    entries = image.core_entries(core)
    routine = Routine(*entries[fns['text','assign']])
    validator, _ = entries[fns['simdutf8','valid_utf8']]
    imports, _ = linkage(image)
    observed = {}
    text_object.release_assign(routine, validator, imports, observed)
    source = f'''import TextObjectCandidate
open Makoto.NativeLoops.Suffix Norito.Native.TextObject
theorem assignmentSlot (m : Memory) (s d n top i : Nat) (valid : Bool)
    (loan : d+65544 ≤ top-8 ∨ top ≤ d) (lo : top-8 ≤ i) (hi : i < top) :
    (nativeAssign {observed['shift']} {observed['used']} m s d n valid).2 i = m i := by
  unfold nativeAssign
  split
  · rfl
  · rename_i small
    split
    · rfl
    · dsimp only
      unfold storeLen move
      split
      · rename_i field; omega
      · split
        · rename_i copied
          have limit : n < 65536 := by
            change ¬ n / 65536 ≠ 0 at small
            omega
          omega
        · rfl
theorem sourceSlot (m : Memory) (s d n top i : Nat) (valid : Bool)
    (sep : s+n ≤ d ∨ d+n ≤ s) (loan : d+65544 ≤ top-8 ∨ top ≤ d)
    (lo : top-8 ≤ i) (hi : i < top) : (sourceAssign m s d n valid).2 i = m i := by
  rw [← assigned _ _ _ _ _ sep]
  exact assignmentSlot _ _ _ _ _ _ _ loan lo hi
#print axioms assignmentSlot
#print axioms sourceSlot
'''
    proof = compile_module(out, 'AssignSlot', source, [out,PIN/'.lake/build/lib/lean'])
    static = {routine.base+4*i for i,w in enumerate(routine.words) if proposed_kind(w)=='indirect'}
    reached = {routine.base+offset for offset in routine.seen}
    return dict(start=routine.base, proof_sha256=proof, indirect_store_pcs=sorted(static),
                source_unreachable_stores=sorted(static-reached), reached_stores=sorted(static&reached),
                validator=validator, external='Darwin memcpy writes its requested range')


def run(image, corepath, out):
    core_raw = corepath.read_bytes()
    core = json.loads(core_raw)
    out = out.resolve()
    results = {name:copy_proof(image,core,full,out/folder) for name,full,folder in
               [('payload::copy_bytes',True,'payload'),('text::copy',False,'text')]}
    results['text::assign'] = assign_proof(image,core,out/'assign')
    report = dict(image_sha256=sha(image.data), core_sha256=sha(core_raw), entries=results)
    write_json(out/'link-slot-copies.json', report)
    return report


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ('image','core','out'):
        parser.add_argument(key, type=Path)
    args = parser.parse_args()
    report = run(Image(args.image), args.core, args.out)
    print({n:len(r['indirect_store_pcs']) for n,r in report['entries'].items()})
