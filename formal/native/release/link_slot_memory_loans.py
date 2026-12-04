"""Specialize the optimized package's checked private/caller write windows to the saved LR word."""
import argparse
import json
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from flow import PIN
from macho import Image, require
from norito import sha, write_json
from release.acyclic_progress import compile_module
from release.guard_indirect_package import GROUPS, conjunction


def range_claim(group, name, depth):
    walk = group != 'frame'
    model = 'Walk' if walk else 'Effects'
    proof = 'walk_intact valid (by decide +kernel) (by decide +kernel) trace' if walk else (
        f'intact sp {depth} 8 valid (by decide +kernel) trace (by decide +kernel)')
    return f'''theorem lr_{name} (sp : Nat) (valid : {depth} ≤ sp) (a b : Mem)
    (trace : {model} sp {depth} {name} a b) : ∀ j, j < 8 → b (sp-8+j) = a (sp-8+j) :=
  {proof}'''


def object_claim(name, depth, size):
    return f'''theorem lr_{name} (top result : Int) (a b : Memory)
    (separate : result+{size} ≤ top-{depth} ∨ top ≤ result)
    (trace : Trace top result {depth} {name} a b) :
    ∀ j : Int, 0 ≤ j → j < 8 → b (top+(-8)+j) = a (top+(-8)+j) :=
  intact (by decide +kernel) separate (by decide +kernel) trace'''


def update_claims(row, sites, depth):
    name = row['routine']; cursor = row['cursor_store_pc']; offset = row['block_from_entry_sp']; width = row['block_bytes']; cap=row['context_bytes']
    result=[f'''theorem lr_indexed (top : Int) (cursor : BitVec 64) (a b : Memory)
    (eff : StoreWrites a b (top+({offset})+((cursor &&& BitVec.ofNat 64 ({width}-1)).toNat : Int)) 1) :
    indexedBlock (atPC {row['block_setup_pc']}) (atPC {row['mask_pc']}) (atPC {cursor}) (depth {cursor}) = some ({offset},{width}) ∧
    SameGuard a b (top+(-8)) := by
  constructor
  · decide +kernel
  · have masked : (cursor &&& BitVec.ofNat 64 ({width}-1)).toNat = cursor.toNat % {width} := by
      change (cursor &&& BitVec.ofNat 64 (2^{width.bit_length()-1}-1)).toNat = cursor.toNat % 2^{width.bit_length()-1}
      rw [BitVec.toNat_and]
      simpa using Nat.and_two_pow_sub_one_eq_mod cursor.toNat {width.bit_length()-1}
    rw [masked] at eff
    exact indexed_preserves (by decide +kernel) (by decide +kernel) top cursor a b eff''']
    for store in row['context_stores']:
        pc,off,n=store['pc'],store['ctx_offset'],store['size']
        result.append(f'''theorem lr_ctx{pc} (top ctx : Int) (a b : Memory)
    (separate : ctx+{cap} ≤ top-{depth} ∨ top ≤ ctx)
    (eff : StoreWrites a b (ctx+{off}) {n}) :
    contextRange (atPC {pc}) = some ({off},{n}) ∧ SameGuard a b (top+(-8)) := by
  constructor
  · decide +kernel
  · exact context_preserves (by decide +kernel) (by decide +kernel) separate a b eff''')
    for c in [c for c in sites if c['caller']==name]:
        pc,state,block,n=c['pc'],c['state_offset_from_entry_sp'],c['block_offset_from_entry_sp'],c['state_bytes']
        result.append(f'''theorem lr_call{pc} (top x29 : Int) (d : Nat) (reach : Reach env f ⟨{pc},d⟩ x29)
    (a b : Memory) (eff : CompressorWrites a b (top-d) (top+({state})) {n}) :
    arguments {pc} (atPC ({pc}-8)) (atPC ({pc}-4)) (atPC {pc}) d {c['target']} (some x29) = some ({state},{block}) ∧
    SameGuard a b (top+(-8)) := by
  have hd := depth_invariant frameInvariant reach
  have hf : x29 = (-16 : Int) := fp_invariant frameInvariant initialFrame allEdges reach _
    (by change fp {pc} = some (-16 : Int); decide +kernel)
  rw [← hd, hf]; rw [← hd] at eff
  exact ⟨decode{pc}, loan_preserves (by decide +kernel) (by decide +kernel) top a b eff⟩''')
    return result


def run(image, guards, out):
    guards, out = guards.resolve(), out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    bodies = guards / 'bodies'
    manifest = json.loads((bodies / 'package-guards.json').read_bytes())
    compiled = bodies / 'PackageGuardBodies.lean'
    require(manifest['image_sha256'] == sha(image.data) and
            manifest['source_sha256'] == sha(compiled.read_bytes()), 'guard windows belong to a different candidate')
    plans = manifest['entries']
    src = ['import PackageGuardBodies', 'set_option maxRecDepth 65536', 'set_option maxHeartbeats 2000000']
    claims = []
    for group, (namespace, report_file, source_name, source_hash, _) in GROUPS.items():
        folder = guards / group
        raw = (folder / report_file).read_bytes()
        require(sha(raw) == manifest['group_reports_sha256'][group], 'guard report changed')
        record = json.loads(raw)
        require(record['image_sha256'] == manifest['image_sha256'], 'mixed guard image')
        if group == 'update':
            for row in record['updates']:
                plan, = [p for p in plans if p['name'] == row['routine'] and p['group'] == group]
                scope = f"GroupUpdate{plan['start']}"
                sites = [c for c in record['sites'] if c['caller'] == row['routine']]
                require(sites, 'unbound SHA compressor storage')
                new = update_claims(row, sites, sites[0]['caller_stack_bytes'])
                src.extend([f'namespace {scope}', 'open Norito.Native.ShaLoans Norito.Release.GuardSha',
                            *new, f'end {scope}'])
                claims.extend(f'{scope}.' + s.split()[1] for s in new)
            continue

        group_src = (folder / source_name).read_bytes()
        require(sha(group_src) == record[source_hash], 'guard proposal changed')
        scope = 'Group' + namespace
        src.append(f'namespace {scope}')
        content = group_src.decode()
        refs = []
        if group in ('frame', 'units', 'sha_fixtures'):
            names = ' Norito.Release.UnitGuards' if group != 'frame' else ''
            src.append('open Norito.Release.GuardWrites' + names)
            pattern = r'^theorem (?:safe|separated)\w+ : \(?(\w+)\)?\.all \(fun r => fits (\d+) r && misses \d+ r\)'
            for name, depth in re.findall(pattern, content, re.M):
                refs.append(name)
                src.append(range_claim(group, name, int(depth)))
            require(len(refs) == len(record['entries']), 'missing fixture footprint')
        else:
            src.append('open Norito.Release.FinalGuard')
            pattern = r'^theorem safe_\w+ : (\w+)\.all \(safe (\d+) (\d+) \(-\d+\)\)'
            for name, depth, size in re.findall(pattern, content, re.M):
                refs.append(name)
                src.append(object_claim(name, int(depth), int(size)))
            cases = sum(len(r.get('cases',[None])) for r in record['entries'])
            require(len(refs) == cases, f'missing {group} write domain: {len(refs)}/{cases}')
        claims.extend(f'{scope}.lr_{name}' for name in refs)
        src.append(f'end {scope}')
    require(len(claims) == len(set(claims)), 'duplicate saved-word theorem')
    src.extend(['open Norito.Release.GuardPackage', conjunction('allBodyLinkSlots',claims),
                '#print axioms allBodyLinkSlots'])
    deps = [out, bodies, guards/'update', guards/'text/domains', guards/'text/object', PIN/'.lake/build/lib/lean']
    proof = compile_module(out, 'SavedLinkBodyLoans', '\n'.join(src)+'\n', deps)
    result = dict(image_sha256=manifest['image_sha256'], guard_module_sha256=manifest['source_sha256'],
                  proof_sha256=proof, routines=[p['name'] for p in plans], claims=claims)
    write_json(out/'link-slot-loans.json', result)
    return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ('image','guards','out'):
        parser.add_argument(key, type=Path)
    args = parser.parse_args()
    report = run(Image(args.image), args.guards, args.out)
    print(len(report['routines']), len(report['claims']))
