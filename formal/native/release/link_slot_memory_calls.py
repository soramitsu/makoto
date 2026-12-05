"""Check the destination and ABI extent of writable call arguments against Norito's saved LR slot."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from flow import lean_lookup, linkage, signed, words
from macho import Image, require
from norito import sha, write_json
from release.acyclic_progress import compile_module
from release.link_slot_memory import runs
from release.link_slot_memory_arguments import analyze, package_loans, required_facts


@dataclass(frozen=True)
class Loan:
    pc: int
    word: int
    dest: int
    reg: int
    width: int
    root: int
    offset: int

    def lean(self):
        return f'⟨{self.pc},{self.word},{self.dest},{self.reg},{self.width},{self.root},{self.offset}⟩'


def call_contract(start, code, loans, facts, owns, depths):
    name = f'Calls{start}'
    end = start + 4*len(code)
    rows = ','.join(f'({pc},{w})' for pc, w in zip(range(start,end,4), code))
    sites = ','.join(x.lean() for x in loans)
    return '\n'.join([f'namespace {name}', 'open Norito.Release.SlotArguments Norito.Release.SlotCallLoans',
        'def depth (p : Nat) : Nat := ' + lean_lookup(runs(start, depths)),
        'def facts (p : Nat) : List Fact := ' + lean_lookup(runs(start, facts)),
        f'def f : Body := ⟨{start},{end},[{rows}],depth,facts⟩',
        f'def loans : List Loan := [{sites}]', f'def owns := {str(owns).lower()}',
        f'def parentSize := inputSize {start}',
        'theorem initial : entryOK f = true := by decide +kernel',
        'theorem edges : f.code.all (localOK env f) = true := by decide +kernel',
        'theorem certified : loans.all (valid f owns inputSize parentSize) = true := by decide +kernel',
        '''theorem addresses {s d roots regs} (site : s ∈ loans) (run : Run env f roots ⟨s.pc,d⟩ regs) :
    s.word >>> 26 = 37 ∧ Norito.Native.Flow.target s.pc (Norito.Native.Flow.bits s.word 0 26) 26 = some s.dest ∧
    inputSize s.dest s.reg = s.width ∧ regs s.reg = BitVec.ofInt 64 (roots s.root+s.offset) ∧
    -(d : Int) ≤ Norito.Release.LinkSlotMemory.limit owns ∧
    (if s.root == 31 then -(d : Int) ≤ s.offset ∧ s.offset+s.width ≤ Norito.Release.LinkSlotMemory.limit owns
     else 0 ≤ s.offset ∧ s.offset+s.width ≤ parentSize s.root) :=
  checked initial edges (List.all_eq_true.mp certified _ site) run
theorem savedBytes {s d roots regs top} {a b : Int → BitVec 8}
    (site : s ∈ loans) (run : Run env f roots ⟨s.pc,d⟩ regs)
    (mapped : 0 ≤ roots s.root+s.offset ∧ roots s.root+s.offset < 2^64)
    (effect : ∀ i, roots 31-d ≤ i →
      (i < (regs s.reg).toNat ∨ ((regs s.reg).toNat : Int)+s.width ≤ i) → b i = a i)
    (privateStack : roots 31 + Norito.Release.LinkSlotMemory.limit owns ≤ top-8)
    (separation : s.root ≠ 31 → roots s.root+parentSize s.root ≤ top-8 ∨ top ≤ roots s.root) :
    Norito.Release.LinkSlotMemory.savedBytes a b top :=
  intact initial edges (List.all_eq_true.mp certified _ site) run mapped effect privateStack separation''',
        '#print axioms savedBytes', f'end {name}'])


def propose(start, code, entries, imports, probes, sizes):
    depths, parents, labels, owns = analyze(start, code, entries, imports, probes, sizes.get(start,{}))
    need = [set() for _ in code]
    loans, missing = [], []
    for i, w in enumerate(code):
        if w >> 26 != 37:
            continue
        pc = start + 4*i
        dest = pc + 4*signed(w & 0x3ffffff, 26)
        for reg, width in sizes.get(dest, {}).items():
            origin = labels[i].get(reg)
            if origin is not None:
                root, off = origin
                if root == 31:
                    within = -depths[i] <= off and off+width <= (-8 if owns else 0)
                else:
                    within = 0 <= off and off+width <= sizes[start][root]
                if within and depths[i] >= (8 if owns else 0):
                    loans.append(Loan(pc, w, dest, reg, width, root, off))
                    need[i].add(reg)
                    continue
            missing.append(dict(pc=pc, callee=dest, reg=reg, extent=width))
    return loans, missing, required_facts(code, labels, parents, need), owns, depths


def verify_joint(calls, arguments, direct):
    """Join every fixed argument of a call using the callee's full ABI size table."""
    receipt = (calls/'link-slot-call-loans.json').read_bytes()
    record = json.loads(receipt)
    out = calls/'joint'
    out.mkdir(exist_ok=True)
    paths = [out,calls,arguments,direct]
    model = compile_module(out, 'SlotCallJoint', (HERE/'slot_call_joint.lean.inc').read_text(), paths)
    imports = record['proof_modules']
    for module, expected in {**imports,'SlotCallTypes':record['abi_table_sha256'],
                             'SlotCallLoans':record['model_sha256']}.items():
        require(sha((calls/(module+'.lean')).read_bytes()) == expected, 'changed call proof '+module)
    lines = ['import SlotCallJoint', *('import '+m for m in imports), 'open SlotArgumentImage',
             'open Norito.Release.LinkSlotMemory Norito.Release.SlotArguments',
             'open Norito.Release.SlotCallLoans Norito.Release.SlotCallJoint',
             'set_option maxRecDepth 65536', 'set_option maxHeartbeats 8000000']
    multiple = 0
    controls = []
    for row in record['routines']:
        lines += [f"namespace Calls{row['start']}",
                  'theorem allFixed : loans.all (complete inputSize loans) = true := by decide +kernel',
                  '''theorem callPreservesBytes (site : Loan) (member : site ∈ loans)
    (run : Run env f roots ⟨site.pc,d⟩ regs)
    (mapped : ∀ s ∈ loans, s.pc = site.pc →
        0 ≤ roots s.root+s.offset ∧ roots s.root+s.offset < 2^64)
    (privateStack : roots 31 + limit owns ≤ top-8)
    (separation : ∀ r, r ≠ 31 → roots r+parentSize r ≤ top-8 ∨ top ≤ roots r)
    (effect : ∀ i, roots 31-d ≤ i →
        (∀ r : Fin 32, 0 < inputSize site.dest r →
          i < (regs r).toNat ∨ ((regs r).toNat : Int)+inputSize site.dest r ≤ i) → b i = a i) :
    Norito.Release.LinkSlotMemory.savedBytes (α := BitVec 8) a b top :=
  Norito.Release.SlotCallJoint.intact initial edges certified (List.all_eq_true.mp allFixed _ member) member run
    mapped privateStack separation effect''',
                  '#print axioms callPreservesBytes']
        by_pc = {}
        for loan in row['loans']:
            by_pc.setdefault(loan['pc'], []).append(loan)
        for pc, group in by_pc.items():
            if len(group) <= 1:
                continue
            multiple += 1
            for loan in group:
                reg = loan['reg']
                lines.append(f'example : complete inputSize (loans.filter (fun s => !(s.pc == {pc} && s.reg == {reg}))) '
                             f'{Loan(**loan).lean()} = false := by decide +kernel')
                controls.append(dict(pc=pc, omitted_register=reg))
        lines.append(f"end Calls{row['start']}")
    proof = compile_module(out, 'AllCallLoans', '\n'.join(lines)+'\n', paths)
    require(not record['unverified_fixed_arguments'], 'incomplete fixed call argument coverage')
    result = dict(image_sha256=record['image_sha256'], core_sha256=record['core_sha256'],
                  source_receipt_sha256=sha(receipt), model_sha256=model, proof_sha256=proof,
                  call_sites=record['call_sites'], arguments=record['checked_arguments'],
                  calls_with_multiple_loans=multiple, rejected_argument_omissions=controls)
    write_json(out/'call-footprints.json',result)
    return result


def run(image, corepath, direct, arguments, out):
    direct, arguments, out = direct.resolve(), arguments.resolve(), out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    raw = corepath.read_bytes()
    core = json.loads(raw)
    stamp = json.loads((arguments/'link-slot-arguments.json').read_bytes())
    require(sha(raw) == stamp['core_sha256'] and sha(image.data) == stamp['image_sha256'],
            'call loans use another image or Core schema')
    dependencies = [out, arguments, direct]
    model = compile_module(out, 'SlotCallLoans', (HERE/'link_slot_memory_calls.lean.inc').read_text(), dependencies)
    fns = {start: core['fns'][i] for i, (start, _) in image.core_entries(core).items()}
    inputs = package_loans(image, core)
    # Bind each immutable Core type's layout to the actual callee PC and ABI register.
    table = [f'  | {start}, {reg} => {size}' for start, sizes in inputs.items() for reg, size in sizes.items()]
    source = ['import SlotArgumentEnv', 'import SlotCallLoans', 'namespace SlotArgumentImage',
              'def inputSize : Nat → Nat → Nat', *table, '  | _, _ => 0', 'end SlotArgumentImage']
    env_hash = compile_module(out, 'SlotCallTypes', '\n'.join(source)+'\n', dependencies)
    entries = set(image.starts)
    imports, probes = linkage(image)
    groups, group, count, rows, missing = [], [], 0, [], []
    for start in sorted(entries):
        code = words(image._function_bytes(start))
        loans, uncovered, facts, owns, depths = propose(start, code, entries, imports, probes, inputs)
        missing.extend(uncovered)
        if not loans:
            continue
        fn = fns.get(start)
        name = '::'.join(fn['name'][k] for k in ('module', 'name')) if fn else f'private_{start}'
        rows.append(dict(start=start, name=name, loans=[x.__dict__ for x in loans]))
        group.append(call_contract(start, code, loans, facts, owns, depths))
        count += len(code)
        if count >= 320:
            groups.append(group)
            group, count = [], 0
    if group:
        groups.append(group)

    def certify(item):
        index, decls = item
        name = f'SavedSlotCalls{index}'
        source = ['import SlotCallTypes', 'open SlotArgumentImage', 'set_option linter.unusedVariables false',
                  'set_option maxRecDepth 65536', 'set_option maxHeartbeats 8000000', *decls]
        return name, compile_module(out, name, '\n'.join(source)+'\n', dependencies)

    with ThreadPoolExecutor(max_workers=3) as pool:
        proofs = dict(pool.map(certify, enumerate(groups)))
    claims = [claim for row in rows for claim in row['loans']]
    report = dict(image_sha256=stamp['image_sha256'], core_sha256=stamp['core_sha256'], model_sha256=model,
                  abi_table_sha256=env_hash, proof_modules=proofs, routines=rows, checked_arguments=len(claims),
                  call_sites=len({s['pc'] for s in claims}), local_stack=sum(s['root']==31 for s in claims),
                  unverified_fixed_arguments=missing)
    write_json(out/'link-slot-call-loans.json', report)
    verify_joint(out, arguments, direct)
    return report


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ('image', 'core', 'direct', 'arguments', 'out'):
        parser.add_argument(arg, type=Path)
    arg = parser.parse_args()
    report = run(Image(arg.image), arg.core, arg.direct, arg.arguments, arg.out)
    print(report['checked_arguments'], report['call_sites'], report['local_stack'],
          len(report['unverified_fixed_arguments']))
