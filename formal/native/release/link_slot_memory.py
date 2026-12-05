"""Check all direct stack writes against the saved link register in a Darwin AArch64 image."""
import argparse
from collections import Counter, deque
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from flow import annotate, lean_lookup, linkage, literal, words
from macho import Image, require
from norito import sha, write_json
from release.acyclic_progress import compile_module
from release.control_bounds import successors


def next_fp(word, depth, known):
    """Propose a frame-pointer origin. GuardModel checks loss of that origin independently."""
    rd, rn = word & 31, word >> 5 & 31
    if word & 0xffc003ff == 0x910003fd:
        return depth == (word >> 10 & 4095) + 16
    if not known:
        return False
    group = word >> 25 & 15
    if group in (5, 7, 8, 9, 13, 15):
        return rd != 29
    if group in (10, 11):
        return True
    vector = bool(word & (1 << 26))
    if word & 0x3a000000 == 0x28000000:
        return (not word & (1 << 22) or vector or (rd != 29 and word >> 10 & 31 != 29)) and (rn != 29 or not word & (1 << 23))
    address_class = word & 0x3b000000
    if address_class in (0x39000000, 0x38000000):
        return (vector or word >> 22 & 3 == 0 or rd != 29) and (rn != 29 or address_class == 0x39000000 or not word & (1 << 10))
    if address_class == 0x18000000:
        return vector or rd != 29
    return rn != 29 or not word & (1 << 23)


def frame_origins(start, code, depths, entries, imports, probes):
    region = range(start, start + 4 * len(code), 4)
    known = {start: False}
    work = deque([start])
    while work:
        pc = work.popleft()
        i = (pc - start) // 4
        output = next_fp(code[i], depths[i], known[pc])
        _, targets = successors(pc, code[i], imports, probes, entries, region)
        for dst in targets:
            require(dst in region, 'nonlocal FP successor')
            value = known.get(dst, True) and output
            if known.get(dst) != value:
                known[dst] = value
                work.append(dst)
    require(len(known) == len(code), 'unreached instruction in frame-pointer proposal')
    return [known[pc] for pc in region]


def proposed_kind(w):
    if (w >> 25 & 15) not in (4, 6, 12, 14):
        return 'idle'
    direct = (w >> 5 & 31) in (29, 31)
    if w & 0x3a000000 == 0x28000000:
        if w & (1 << 22):
            return 'idle'
        if w & 0x3f == 0x3d and w >> 10 & 31 == 30 and w >> 30 == 2 and direct and not w & (1 << 26):
            return 'save'
    elif w & 0x3b000000 in (0x39000000, 0x38000000):
        if (w >> 22 & (1 if w & (1 << 26) else 3)) != 0:
            return 'idle'
    else:
        return 'idle'
    return 'stackStore' if direct else 'indirect'


def runs(start, values):
    return [(start + 4 * i, val) for i, val in enumerate(values) if not i or val != values[i-1]]


def compile_model(out):
    out = out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    search = [out]
    compile_module(out, 'Flow', (HERE.parent/'Flow.lean').read_text(), search)
    compile_module(out, 'GuardModel', 'import Flow\n' + (HERE/'guards.lean.inc').read_text(), search)
    compile_module(out, 'LinkRegister', (HERE/'link_register.lean.inc').read_text(), search)
    return compile_module(out, 'LinkSlotMemory', (HERE/'link_slot_memory.lean.inc').read_text(), search)


def run(image, out):
    out = out.resolve()
    search = [out]
    model = compile_model(out)
    entries, (imports, probes) = set(image.starts), linkage(image)
    fatal = sorted(pc for pc, name in imports.items() if name in ('_exit','___stack_chk_fail'))
    header = ['import LinkSlotMemory', 'open Norito.Native.Flow Norito.Release.LinkSlotMemory',
              'set_option maxRecDepth 65536', 'set_option maxHeartbeats 3000000', 'set_option linter.unusedVariables false',
              f'def env : Env := ⟨{literal(sorted(entries))},{literal(sorted(imports))},{literal(fatal)},{literal(sorted(probes))}⟩']
    groups, declarations, rows_in_group, details = [], [], 0, []
    predicates, witnesses = [], []
    for start in sorted(entries):
        code = words(image._function_bytes(start))
        depths, _ = annotate(start, code, entries, imports, probes)
        require(all(d is not None for d in depths), 'missing stack depth')
        fps = frame_origins(start, code, depths, entries, imports, probes)
        kinds = [proposed_kind(w) for w in code]
        owns = 'save' in kinds
        end = start + 4*len(code)
        d = f'd{start}'; fp = f'fp{start}'; own = str(owns).lower()
        declarations.extend([f'def {d} (p : Nat) : Nat := ' + lean_lookup(runs(start, depths)),
                    f'def {fp} (p : Nat) : Bool := (' + lean_lookup(runs(start,[int(x) for x in fps])) + ' : Nat) == 1',
                    f'theorem entry{start} : {d} {start} = 0 ∧ {fp} {start} = false := by decide +kernel'])
        predicates.append(f"({d} {start} = 0 ∧ {fp} {start} = false)")
        witnesses.append(f"entry{start}")
        for first in range(0, len(code), 48):
            chunk = [f'⟨{start+4*i},{code[i]},{depths[i]},{str(fps[i]).lower()},.{kinds[i]}⟩'
                     for i in range(first, min(first+48, len(code)))]
            pc = start + 4*first
            declarations += [f'def rows{pc} : List Row := [{",".join(chunk)}]',
                    f'theorem checks{pc} : (rows{pc}.all (rowOK env {start} {end} {own} {d} {fp})) = true := by decide +kernel']
            predicates.append(f'((rows{pc}.all (rowOK env {start} {end} {own} {d} {fp})) = true)')
            witnesses.append(f'checks{pc}')
        details.append({'start':start, 'instructions':len(code), 'owns_saved_lr':owns, 'kinds':dict(Counter(kinds)),
                        'indirect_store_pcs':[start+4*i for i,k in enumerate(kinds) if k=='indirect']})
        rows_in_group += len(code)
        if rows_in_group >= 500:
            groups.append((declarations, predicates, witnesses))
            declarations, predicates, witnesses, rows_in_group = [], [], [], 0
    if declarations:
        groups.append((declarations, predicates, witnesses))
    def certify(item):
        index, (decls, props, proofs) = item
        name = f'LinkSlotWords{index}'
        source = [*header[:-1], f'namespace {name}', header[-1], *decls,
                  'def Contract : Prop := ' + ' ∧\n'.join(props),
                  'theorem qualified : Contract := ⟨' + ','.join(proofs) + '⟩',
                  '#print axioms qualified', f'end {name}']
        return name, compile_module(out, name, '\n'.join(source)+'\n', search)
    with ThreadPoolExecutor(max_workers=3) as pool:
        proofs = dict(pool.map(certify, enumerate(groups)))
    names = list(proofs)
    package = [*(f'import {name}' for name in names),
               'theorem allLinkedStackWords : ' + ' ∧ '.join(name+'.Contract' for name in names) + ' :=',
               '  ⟨' + ','.join(name+'.qualified' for name in names) + '⟩',
               '#print axioms allLinkedStackWords']
    aggregate = compile_module(out, 'AllLinkedStackWords', '\n'.join(package)+'\n', search)
    mutations = compile_module(out, 'LinkSlotMutationChecks', '''import LinkSlotMemory
open Norito.Release.LinkSlotMemory
-- At depth 64, [SP,#48..55] misses the saved LR. [SP,#56..63] overwrites it.
example : classify true false 0xf9001be8 64 = some .stackStore ∧
    classify true false 0xf9001fe8 64 = none := by decide +kernel
-- Changing X30 to X28 in the sole retirement-slot save no longer qualifies the store.
example : classify true false 0xa9037bfd 64 = some .save ∧
    classify true false 0xa90373fd 64 = none := by decide +kernel
-- ADD X29,SP,#48 establishes FP at -16. #40 does not, so the next FP-relative store is rejected.
example : nextFP 0x9100c3fd 64 false = true ∧ nextFP 0x9100a3fd 64 false = false ∧
    classify true false 0xf90003a8 64 = none := by decide +kernel
''', search)
    totals = Counter()
    for row in details:
        totals.update(row['kinds'])
    require(sum(totals.values())*4 == image.text.size, 'incomplete linked image')
    report = dict(image_sha256=sha(image.data), model_sha256=model, entries=len(details),
                  instructions=sum(totals.values()), store_kinds=dict(totals), routines=details, proof_modules=proofs, package_proof_sha256=aggregate,
                  mutation_proof_sha256=mutations, rejected_mutations=3)
    write_json(out/'link-slot-memory.json', report)
    return report


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('image', type=Path); parser.add_argument('out', type=Path)
    args = parser.parse_args()
    result = run(Image(args.image), args.out)
    print(result['entries'], result['instructions'], result['store_kinds'])
