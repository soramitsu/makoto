"""Prove the encoder backpatch and its linked payload callee return on every typed input."""

import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from field_marks import Marker, bind
from flow import linkage
from length_write import W
from macho import Image, require
from norito import sha, write_json
from release.acyclic_progress import compile_module, get_report
from release.fields import FieldTrace, execute, field_cases
from utf8 import Routine


def field_total(routine, imports, costs):
    declarations = ['import FieldProgress', 'namespace FieldProgress', 'set_option maxRecDepth 65536',
                    'set_option linter.unusedVariables false', 'set_option maxHeartbeats 0',
                    'inductive NativeReturn : Nat → Int → Int → Int → Int → Nat → Prop where']
    names = {}
    for layout, width, region in field_cases():
        state = FieldTrace(layout, width, region)
        guards = []
        cost = execute(routine, imports, state, guards)
        case = f'layout{layout}_width{width}_{region}'
        require(costs[case] == cost, 'field instruction count changed')
        expected = ','.join(f'({pc}, decide ({term}))' for pc, term, _ in guards)
        declarations.append(f'  | {case} {state.hypotheses()} '
                            f'(trace : walk raw {cost} entryPC [{expected}] = some {cost}) : '
                            f'NativeReturn {layout} base pos child lim {cost}')
        names[layout, width, region] = case, cost

    def conclude(layout, width, region, indent):
        name, n = names[layout, width, region]
        args = 'base pos child lim'
        proofs = 'hp hc hl address'
        if region in ('fit', 'capacity'):
            args += ' v'
            proofs += ' rfl span'
        facts = f'{args} {proofs} (by omega)'
        return f'{indent}exact ⟨{n}, .{name} {facts} ({name} {facts}), by decide⟩'

    domain = (f'(base pos child lim : Int) (hp : 0 ≤ pos ∧ pos < {W}) '
              f'(hc : 0 ≤ child ∧ child < {W}) (hl : 0 ≤ lim ∧ lim < {W}) '
              f'(address : 0 ≤ base ∧ base + lim < {W})')
    cap = max(costs.values())
    for layout in range(3):
        reserve = 1 if layout else 8
        proof = [f'theorem returns{layout} {domain} : ∃ n, NativeReturn {layout} base pos child lim n ∧ n ≤ {cap} := by']
        for condition, region in [('lim < child', 'beyond'), ('child < pos', 'order'),
                                  (f'child < pos + {reserve}', 'reservation')]:
            proof.extend([f'  by_cases h_{region} : {condition}', conclude(layout, 1, region, '  · ')])
        proof += [f'  let v := child - (pos + {reserve})', f'  have bounded : 0 ≤ v ∧ v < {W} := by dsimp [v]; omega']
        if layout:
            proof.append('  rcases widths_total v bounded with ' + ' | '.join(['span'] * 10))
            for width in range(1, 11):
                if width == 1:
                    proof.append(conclude(layout, width, 'fit', '  · '))
                else:
                    proof += [f'  · by_cases overflow : lim < child + {width-1}',
                              conclude(layout, width, 'capacity', '    · '), conclude(layout, width, 'fit', '    · ')]
        else:
            proof += ['  have span := bounded', conclude(layout, 1, 'fit', '  ')]
        declarations.extend(proof)
    declarations.extend([f'theorem nativeReturns (layout : Fin 3) {domain} :',
                         f'    ∃ n, NativeReturn layout.val base pos child lim n ∧ n ≤ {cap} := by',
                         '  have cases : layout.val = 0 ∨ layout.val = 1 ∨ layout.val = 2 := by omega',
                         '  rcases cases with h | h | h <;> rw [h]',
                         *(f'  exact returns{i} base pos child lim hp hc hl address' for i in range(3)),
                         'end FieldProgress', '#print axioms FieldProgress.nativeReturns'])
    return '\n'.join(declarations) + '\n'


def run(image, core, out, field):
    out = out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    field = field.resolve()
    bind(core)
    rows = {f['name']['module'] + '::' + f['name']['name']: Routine(*row)
            for i, row in image.core_entries(core).items() for f in [core['fns'][i]]}
    payload = rows['payload::finish_field']
    encoder = rows['encoder::finish_field']
    report = get_report(field, 'field-progress.json', sha(image.data))
    result = report['entries']['payload::finish_field']
    require(result['pc'] == payload.base and report['proof_sha256'] == sha((field/'FieldProgress.lean').read_bytes()),
            'unbound field backpatch proof')
    imports, _ = linkage(image)
    total = field_total(payload, imports, result['instruction_counts'])
    proof = compile_module(out, 'FieldTotal', total, [out, field])
    return wrapper(image, encoder, payload, out, field, result['instruction_bound_including_ret'], proof)


def wrapper(image, encoder, payload, out, field, limit, total_hash):
    from graphlib import TopologicalSorter
    from itertools import product
    from release.control_bounds import successors, table_source

    # Check the exact register and descriptor handoff for all writer states,
    # including either possible result of the payload call.
    for state in product(range(3), range(2), range(2), range(2), range(2)):
        marker = Marker('finish_field', *state)
        marker.exec(encoder, payload.base)
        marker.verify()
    require(len(encoder.seen) == len(encoder.words), 'uninterpreted writer instruction')
    start = encoder.base
    end = start + 4*len(encoder.words)
    edges = {}
    calls = []
    for j, word in enumerate(encoder.words):
        pc = start + 4*j
        kind, dests = successors(pc, word, {}, {}, {payload.base}, None)
        if kind == 'call':
            require(dests[0] == payload.base, 'unexpected field wrapper callee')
            calls.append(pc)
            dests = dests[1:]
        require(all(start <= q < end for q in dests), 'branch outside field wrapper')
        edges[pc] = dests
    call_pc, = calls
    costs = {}
    for pc in TopologicalSorter(edges).static_order():
        costs[pc] = 1 + max((costs[q] for q in edges[pc]), default=0) + (limit if pc == call_pc else 0)
    table = table_source([(pc, word, costs[pc], start, end) for pc, word in
                          ((start + 4*j, w) for j, w in enumerate(encoder.words))])
    closure = [out, field]
    compile_module(out, 'Acyclic', 'import ControlBounds\n'+(HERE/'acyclic_progress.lean.inc').read_text(), closure)
    # Every path reaching the BL has the same prefix. It spills the caller's
    # descriptor and loads the Writer cursor and Layout before assigning X0-X3.
    prefix = [*range(8), *range(13,24)]
    words_before_bl = [
        0xd100c3ff, 0xa9014ff4, 0xa9027bfd, 0x910083fd,
        0x3dc00020, 0x3d8003e0, 0x39406008, 0x340000c8,
        0xf9401008, 0xeb02011f, 0x54000221, 0xaa0303f3,
        0xf9400808, 0xaa0003f4, 0xb9400003, 0x910003e0,
        0xaa0203e1, 0xaa0803e2]
    require(call_pc == start+4*prefix[-1] and len(words_before_bl)==len(prefix)-1, 'changed field handoff')
    lines = [
        'import Acyclic', 'import FieldTotal', 'import Lean', 'namespace FieldWriter',
        'open Norito.Native.Flow Norito.Release.Bounds Norito.Release.Acyclic',
        'set_option maxRecDepth 65536', 'set_option maxHeartbeats 0',
        f'def table : Table := {table}', f'def env : Env := ⟨#[{start},{payload.base}],#[],#[],#[]⟩',
        f'def start := {start}', f'def site := {call_pc}', f'def target := {payload.base}',
        f'def cap := {limit}', f'def bound := {costs[start]}',
        'def limit (p d : Nat) : Option Nat := if p = site ∧ d = target then some cap else none',
        'def op (p : Nat) := decodeOp env limit p (lookup table p)',
        f'def pcs := (List.range {len(encoder.words)}).map fun n => start + 4*n',
        'def successors (p : Nat) : List Nat := match op p with',
        '  | some (.go q) => [q] | some (.choose a b) => [a,b]',
        '  | some (.leafCall _ q _) => [q] | _ => []',
        'def predecessors (p : Nat) := pcs.filter fun q => (successors q).contains p',
        f'def setupPCs : List Nat := {prefix}.map fun j => start + 4*j',
        'def handoffChecked := (setupPCs.zip setupPCs.tail).all (fun (p,q) => predecessors q == [p]) &&',
        f'  (setupPCs.dropLast.map (fun p => (lookup table p).code) == {words_before_bl}) &&',
        '  (setupPCs.getLast? == some site) && (setupPCs.head? == some start) &&',
        '  (op site == some (.leafCall target (site+4) cap))',
        'theorem argumentsChecked : handoffChecked = true := by decide +kernel',
        'theorem credit : creditAt table start = bound := by decide +kernel',
        'theorem ranked : certificate env limit table = true := by decide +kernel',
        'def leaf (layout : Fin 3) (base mark cursor capacity : Int) (_history : List Nat) (p d n : Nat) : Prop :=',
        '  p = site ∧ d = target ∧ handoffChecked = true ∧',
        '  FieldProgress.NativeReturn layout.val base mark cursor capacity n',
        'theorem nativeReturns (pick : List Nat → Nat → Bool) (layout : Fin 3) (base mark cursor capacity : Int)',
        f'    (hp : 0 ≤ mark ∧ mark < {W}) (hc : 0 ≤ cursor ∧ cursor < {W})',
        f'    (hl : 0 ≤ capacity ∧ capacity < {W}) (address : 0 ≤ base ∧ base+capacity < {W}) :',
        '    ∃ n, Returns op pick (leaf layout base mark cursor capacity) [] start n ∧ n ≤ bound := by',
        '  rw [← credit]',
        '  apply composed ranked pick _ _ [] start (by decide +kernel)',
        '  intro hist p d k hk',
        '  unfold limit at hk', '  split at hk',
        '  · rename_i good', '    obtain ⟨r, hr, cost⟩ := FieldProgress.nativeReturns layout base mark cursor capacity hp hc hl address',
        '    have same : k = cap := (Option.some.inj hk).symm',
        '    exact ⟨r, ⟨good.1, good.2, argumentsChecked, hr⟩, same ▸ cost⟩',
        '  · contradiction',
        'theorem selfLoopRejected :',
        '    ((decodeOp env limit site {(lookup table site) with code := 0x14000000}).map',
        '    (Norito.Release.Acyclic.fits (creditAt table) (creditAt table site))).getD false = false := by decide +kernel',
        'end FieldWriter', 'run_cmd do', '  for n in [``FieldWriter.nativeReturns, ``FieldWriter.selfLoopRejected] do',
        '    for ax in ← Lean.collectAxioms n do',
        '      unless [``propext, ``Quot.sound, ``Classical.choice].contains ax do throwError "unexpected axiom {ax}"',
        '#print axioms FieldWriter.nativeReturns', '']
    proof = compile_module(out, 'FieldWriter', '\n'.join(lines), closure)
    report = {'image_sha256': sha(image.data), 'total_sha256': total_hash, 'proof_sha256': proof,
              'entries': {'encoder::finish_field': {'pc':start, 'instruction_bound_including_ret':costs[start],
                          'callee_site':call_pc, 'callee':payload.base, 'callee_bound':limit}},
              'theorem':'FieldWriter.nativeReturns',
              'domain':'valid private Darwin stack, disjoint writer and mutable buffer loans, typed Layout, and returning Darwin memmove'}
    write_json(out/'field-wrapper.json', report)
    return report


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ('image','core','field','out'):
        parser.add_argument(key, type=Path)
    args = parser.parse_args()
    print(run(Image(args.image), json.loads(args.core.read_bytes()), args.out, args.field)['entries'])
