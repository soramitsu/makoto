"""Check native register provenance and byte bounds for indirect stores to incoming ABI loans and private stack."""
import argparse
from collections import defaultdict, deque
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from core_closed import abi_layout
from core_expr import Unsupported
from flow import annotate, lean_lookup, linkage, literal, signed, words
from literal_io import formatter_cache
from macho import Image, require
from norito import sha, write_json
from release.acyclic_progress import compile_module
from release.control_bounds import successors
from release.link_slot_memory import proposed_kind, runs


def reg_source(w, r):
    rd, rn = w & 31, w >> 5 & 31
    keep = (r, 0)
    if w & 0xff800000 in (0x91000000, 0xd1000000):
        k = (w >> 10 & 4095) << (12 if w >> 22 & 1 else 0)
        return (rn, -k if w >> 30 & 1 else k) if r == rd else keep
    if w & 0xffe0ffe0 == 0xaa0003e0:
        rm = w >> 16 & 31
        return (None if rm == 31 else (rm, 0)) if r == rd else keep
    if w >> 26 == 37 or w == 0xd63f0200:
        return keep if 19 <= r <= 29 else None
    if (w == 0xd65f03c0 or w >> 26 == 5 or w & 0xff000010 == 0x54000000 or
            w & 0x7e000000 in (0x34000000, 0x36000000)):
        return keep
    # CCMP/CCMN replace NZCV only. The low nibble supplies flags on the false path.
    if w & 0x3fe00410 == 0x3a400000:
        return keep
    if w >> 25 & 15 in (5, 7, 8, 9, 13, 15):
        return None if rd == r else keep
    vector = bool(w & (1 << 26))
    if w & 0x3a000000 == 0x28000000:
        if rn == r and w >> 23 & 1:
            return None
        return None if not vector and w >> 22 & 1 and r in (rd, w >> 10 & 31) else keep
    cls = w & 0x3b000000
    if cls in (0x39000000, 0x38000000):
        if cls == 0x38000000 and rn == r and w >> 10 & 1:
            return None
        return None if not vector and w >> 22 & 3 and rd == r else keep
    if cls == 0x18000000:
        return None if not vector and rd == r else keep
    if w & 0xffe0fc00 == 0x4d40cc00:
        return keep
    return None


def immediate_store(w):
    base = w >> 5 & 31
    vector = w >> 26 & 1
    if w & 0x3a000000 == 0x28000000:
        mode = w >> 23 & 3
        scale = w >> 30
        width = 4 << (scale if vector else scale // 2)
        off = 0 if mode == 1 else signed(w >> 15 & 127, 7) * width
        return base, off, 2*width
    width = 16 if vector and w >> 22 & 3 == 2 else 1 << (w >> 30)
    if w & 0x3b000000 == 0x39000000:
        return base, (w >> 10 & 4095) * width, width
    if w >> 21 & 1:
        return None
    return base, 0 if w >> 10 & 3 == 1 else signed(w >> 12 & 511, 9), width


def incoming_loans(core, fn):
    """Follow the same Apple C ABI parameter layout used by the closed Core call proofs."""
    sizes = {}
    result = abi_layout(core, fn['ret'])
    if result.size > 16:
        sizes[8] = result.size
    register = 0
    for arg in fn['params']:
        if arg['mode'] == 'Ghost':
            continue
        if register >= 8:
            break
        ty = fn['locals'][arg['local']]['ty']
        mode = arg['mode']
        if isinstance(ty, dict) and 'Slice' in ty:
            # A slice in this ABI is a pointer to a descriptor. The allocation behind its
            # data field is a separate loan; passing the descriptor grants no data-field writes.
            register += 1
            continue
        try:
            size = abi_layout(core, ty).size
        except Unsupported:
            break  # Later parameter placement requires a reviewed ABI layout.
        if mode in ('Ref', 'RefMut') or size > 16:
            if mode == 'RefMut' or mode == 'Value':
                sizes[register] = size
            register += 1
        else:
            register += (size + 7) // 8
    return sizes


def package_loans(image, core):
    table = {start: incoming_loans(core, core['fns'][index])
             for index, (start, _) in image.core_entries(core).items()}
    # The compiler's private literal specialization has two extra (valid, value) byte pairs.
    # Every internal call providing them is checked in link_slot_memory_calls.
    private = image.address(formatter_cache(core))
    require(private in image.starts and private not in table, 'missing private literal specialization')
    table[private] = {3: 2, 4: 2}
    return table


def origin_map(code, depths, children, sizes):
    labels = [None] * len(code)
    labels[0] = {r: (r, 0) for r in sizes}
    work = deque([0])
    while work:
        i = work.popleft()
        known = labels[i]
        after = {}
        for r in range(31):
            src = reg_source(code[i], r)
            if src is None:
                continue
            n, k = src
            origin = (31, -depths[i]) if n == 31 else known.get(n)
            if origin is not None:
                root, off = origin
                after[r] = (root, off+k)
        for j in children[i]:
            old = labels[j]
            new = after if old is None else {r: x for r, x in old.items() if after.get(r) == x}
            if new != old:
                labels[j] = new
                work.append(j)
    require(all(q is not None for q in labels), 'unreached origin row')
    return labels


@dataclass(frozen=True)
class Site:
    pc: int
    word: int
    base: int
    offset: int
    width: int
    root: int
    root_offset: int

    def lean(self):
        return f'⟨{self.pc},{self.word},{self.base},{self.offset},{self.width},{self.root},{self.root_offset}⟩'


def analyze(start, code, entries, imports, probes, sizes):
    end = start + 4*len(code)
    region = range(start, end, 4)
    depths, _ = annotate(start, code, entries, imports, probes)
    require(None not in depths, 'unreached depth')
    children = [tuple((p-start)//4 for p in successors(pc, w, imports, probes, entries, region)[1])
                for pc, w in zip(region, code)]
    parents = defaultdict(set)
    for i, nodes in enumerate(children):
        for j in nodes:
            parents[j].add(i)
    labels = origin_map(code, depths, children, sizes)
    owns = any(proposed_kind(w) == 'save' for w in code)
    return depths, parents, labels, owns


def propose(start, code, entries, imports, probes, sizes):
    depths, parents, labels, owns = analyze(start, code, entries, imports, probes, sizes)
    sites, need = [], [set() for _ in code]
    for i, w in enumerate(code):
        if proposed_kind(w) != 'indirect':
            continue
        op = immediate_store(w)
        if op is None:
            continue
        base, disp, width = op
        if base not in labels[i]:
            continue
        root, add = labels[i][base]
        off = add + disp
        if root == 31:
            safe = off + width <= (-8 if owns else 0)
        else:
            safe = 0 <= off and off + width <= sizes[root]
        if safe:
            sites.append(Site(start+4*i, w, base, disp, width, root, off))
            need[i].add(base)
    return sites, required_facts(code, labels, parents, need), owns, depths


def required_facts(code, labels, parents, need):
    # Keep only facts on which the certified store or call addresses depend.
    pending = deque((i, r) for i, facts in enumerate(need) for r in facts)
    while pending:
        i, r = pending.popleft()
        for parent in parents[i]:
            src, _ = reg_source(code[parent], r)
            if src != 31 and src not in need[parent]:
                require(src in labels[parent], 'missing predecessor origin')
                need[parent].add(src)
                pending.append((parent, src))
    facts = ['[' + ','.join(f'⟨{r},{labels[i][r][0]},{labels[i][r][1]}⟩' for r in sorted(rs)) + ']'
             for i, rs in enumerate(need)]
    return facts


def function_claim(start, code, sites, facts, owns, depths, sizes):
    span = range(start, start+4*len(code), 4)
    sizes_match = '\n'.join(f'  | {r} => {n}' for r,n in sizes.items())
    name = f'Entry{start}'
    lines = [f'namespace {name}', 'open Norito.Release.SlotArguments',
             'def depth (p : Nat) : Nat := ' + lean_lookup(runs(start, depths)),
             'def facts (p : Nat) : List Fact := ' + lean_lookup(runs(start, facts)),
             'def bytes : Nat → Nat\n' + sizes_match + '\n  | _ => 0',
             'def code : List (Nat × Nat) := [' + ','.join(f'({pc},{w})' for pc,w in zip(span, code)) + ']',
             f'def f : Body := ⟨{start},{span.stop},code,depth,facts⟩',
             'def sites : List Site := [' + ','.join(s.lean() for s in sites) + ']',
             f'def owns := {str(owns).lower()}',
             'theorem first : entryOK f = true := by decide +kernel',
             'theorem edges : f.code.all (localOK env f) = true := by decide +kernel',
             'theorem stores : sites.all (siteOK f owns bytes) = true := by decide +kernel',
             '''theorem addresses {roots d regs s} (site : s ∈ sites) (run : Run env f roots ⟨s.pc,d⟩ regs) :
    regs s.base + BitVec.ofInt 64 s.offset = BitVec.ofInt 64 (roots s.root + s.rootOffset) ∧
    Norito.Release.LinkSlotMemory.decodeWrite s.word = some (.immediate s.base s.offset s.width) ∧
    (if s.root == 31 then s.rootOffset+s.width ≤ Norito.Release.LinkSlotMemory.limit owns
     else 0 ≤ s.rootOffset ∧ s.rootOffset+s.width ≤ bytes s.root) :=
  effectiveAddress first edges run (List.all_eq_true.mp stores _ site)''',
             '''theorem savedByte {roots d regs s top} {a b : Int → BitVec 8} (site : s ∈ sites)
    (run : Run env f roots ⟨s.pc,d⟩ regs)
    (mapped : 0 ≤ roots s.root+s.rootOffset ∧ roots s.root+s.rootOffset < 2^64)
    (effect : let addr : Int := (regs s.base + BitVec.ofInt 64 s.offset).toNat
              Norito.Release.LinkSlotMemory.writesWithin a b addr (addr+s.width))
    (privateStack : roots 31 + Norito.Release.LinkSlotMemory.limit owns ≤ top-8)
    (separation : s.root ≠ 31 → roots s.root + bytes s.root ≤ top-8 ∨ top ≤ roots s.root) :
    Norito.Release.LinkSlotMemory.savedBytes a b top :=
  checkedBytes first edges run (List.all_eq_true.mp stores _ site) mapped effect privateStack separation''',
             '#print axioms addresses', '#print axioms savedByte', f'end {name}']
    return '\n'.join(lines)


def compose_stores(out, search, modules, routines):
    """Apply the physical byte-write semantics to every certified argument store."""
    memory = compile_module(out, 'StoreEffects', (HERE/'store_effects.lean.inc').read_text(), search)
    model = compile_module(out, 'SlotArgumentStore', (HERE/'slot_argument_store.lean.inc').read_text(), search)
    source = [*(f'import {mod}' for mod in sorted(modules)), 'import SlotArgumentStore', 'import Lean',
              'open SlotArgumentImage Norito.Release.SlotArguments Norito.Release.StoreEffects']
    for row in routines:
        start = row['start']
        source.extend([f'namespace Entry{start}',
            'theorem bases : sites.all (fun s => decide (s.base ≠ 31)) = true := by decide +kernel',
            '''theorem physical {roots d regs s op} (atSite : s ∈ sites) (run : Run env f roots ⟨s.pc,d⟩ regs)
    (decoded : Norito.Release.StoreEffects.decode s.word = some (some op))
    (top : Nat) (valid : top ≤ 2^64)
    (mapped : 0 ≤ roots s.root+s.rootOffset ∧ roots s.root+s.rootOffset < 2^64)
    (stack : roots 31 + Norito.Release.LinkSlotMemory.limit owns ≤ (top : Int)-8)
    (loan : s.root ≠ 31 → roots s.root+bytes s.root ≤ 2^64 ∧
        (roots s.root+bytes s.root ≤ (top : Int)-8 ∨ (top : Int) ≤ roots s.root))
    (vec : Nat → BitVec 128) (sp : W) (mem : Norito.Release.Guards.Memory) (p : Nat)
    (lo : top-8 ≤ p) (hi : p < top) :
    execute op regs vec sp mem (BitVec.ofNat 64 p) = mem (BitVec.ofNat 64 p) := by
  obtain ⟨addr,shape,bound⟩ := addresses atSite run
  exact physicalStore (of_decide_eq_true (List.all_eq_true.mp bases s atSite)) addr shape bound
      decoded top valid mapped stack loan vec sp mem p lo hi''', '#print axioms physical', f'end Entry{start}'])
    proof = compile_module(out, 'ArgumentPhysicalStores', '\n'.join(source)+'\n', search)
    return dict(byte_model_sha256=memory, store_model_sha256=model, proof_sha256=proof)


def check_conditional_compares(image, out, search):
    flags = {pc+4*i: w for pc in image.starts for i,w in enumerate(words(image._function_bytes(pc)))
             if w & 0x3fe00410 == 0x3a400000}
    require(flags, 'no conditional compares in linked image')
    # Keep the NZCV literal and change the instruction class to ADDS X0,X10,#4.
    # This really writes the record-pointer register on the concrete encoder path.
    candidate = next(pc for pc,w in flags.items() if w == 0xfa442940)
    changed = 0xb1001140
    source = f"""import SlotArguments
open Norito.Release.SlotArguments
namespace FlagsOnly
def words : List Nat := {sorted(set(flags.values()))}
def preserved (w : Nat) := (List.range 31).all fun r => decide (source w r = some (r,0))
theorem flagsOnly : words.all preserved = true := by decide +kernel
theorem lostOrigin : source {flags[candidate]} 0 = some (0,0) ∧ source {changed} 0 = none := by decide +kernel
end FlagsOnly
"""
    proof = compile_module(out,'ConditionalCompareOrigins',source,search)
    return dict(instructions=len(flags),mutated_pc=candidate, original=flags[candidate],
                changed_word=changed,source_sha256=proof)


def run(image, corepath, direct, out):
    direct, out = direct.resolve(), out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    core_raw = corepath.read_bytes()
    core = json.loads(core_raw)
    image_hash = sha(image.data)
    receipt = json.loads((direct / 'link-slot-memory.json').read_bytes())
    require(receipt['image_sha256'] == image_hash, 'stack-word image mismatch')
    search = [out, direct]
    model = compile_module(out, 'SlotArguments', (HERE/'link_slot_memory_arguments.lean.inc').read_text(), search)
    entries = set(image.starts)
    imports, probes = linkage(image)
    fatal = sorted(pc for pc, name in imports.items() if name in ('_exit','___stack_chk_fail'))
    env = (f'def env : Norito.Native.Flow.Env := ⟨{literal(sorted(entries))},{literal(sorted(imports))},'
           f'{literal(fatal)},{literal(sorted(probes))}⟩')
    compile_module(out, 'SlotArgumentEnv', 'import SlotArguments\nnamespace SlotArgumentImage\n'+env+
                   '\nend SlotArgumentImage\n', search)
    named = {start: core['fns'][fid] for fid,(start, _) in image.core_entries(core).items()}
    inputs = package_loans(image, core)
    results, routines, group, count, groups = [], [], [], 0, []
    for start in sorted(entries):
        code = words(image._function_bytes(start))
        fn = named.get(start)
        sizes = inputs.get(start, {})
        sites, facts, owns, depths = propose(start, code, entries, imports, probes, sizes)
        if not sites:
            continue
        group.append(function_claim(start, code, sites, facts, owns, depths, sizes))
        count += len(code)
        if count >= 320:
            groups.append(group)
            group, count = [], 0
        name = '::'.join(fn['name'][k] for k in ('module','name')) if fn else f'private_{start}'
        routines.append(dict(name=name, start=start, writes=[s.__dict__ for s in sites], incoming_loans=sizes))
    if group:
        groups.append(group)

    def certify(item):
        index, decls = item
        name = f'SlotArgumentRoutines{index}'
        source = ['import SlotArgumentEnv', 'open SlotArgumentImage',
                  'set_option linter.unusedVariables false', 'set_option maxRecDepth 65536',
                  'set_option maxHeartbeats 8000000', *decls]
        return name, compile_module(out, name, '\n'.join(source)+'\n', search)

    with ThreadPoolExecutor(max_workers=3) as pool:
        results = dict(pool.map(certify, enumerate(groups)))
    stores = [s for r in routines for s in r['writes']]
    physical = compose_stores(out, search, results, routines)
    comparisons = check_conditional_compares(image, out, search)
    report = dict(image_sha256=image_hash, core_sha256=sha(core_raw), model_sha256=model, proof_modules=results,
                  conditional_compares=comparisons, physical_stores=physical,
                  routines=routines, indirect_stores=len(stores), private_stack=sum(s['root']==31 for s in stores),
                  incoming_loan=sum(s['root']!=31 for s in stores))
    write_json(out/'link-slot-arguments.json', report)
    return report


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ('image','core','direct','out'):
        parser.add_argument(arg, type=Path)
    args = parser.parse_args()
    result = run(Image(args.image), args.core, args.direct, args.out)
    print(result['indirect_stores'], result['private_stack'], result['incoming_loan'], len(result['routines']))
