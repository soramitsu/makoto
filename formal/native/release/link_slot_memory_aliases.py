"""Certify all finite stack aliases reaching indirect stores after control-flow joins."""
import argparse
from collections import deque
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from flow import lean_lookup, linkage, words
from macho import Image, require
from norito import sha, write_json
from release.acyclic_progress import compile_module
from release.link_slot_memory import proposed_kind, runs
from release.link_slot_memory_arguments import analyze, immediate_store, reg_source


def choices(w, r):
    a, b = w >> 5 & 31, w >> 16 & 31
    if w & 0xffe00c00 == 0x9a800000 and w & 31 == r and 31 not in (a,b):
        return a, b
    return ()


def possibilities(code, parents, depths):
    children = [[] for _ in code]
    for dst, preds in parents.items():
        for pred in preds:
            children[pred].append(dst)
    labels = [None]*len(code)
    labels[0] = {}
    work = deque([0])
    while work:
        i = work.popleft()
        regs = {}
        for r in range(31):
            csel = choices(code[i], r)
            if csel:
                a, b = csel
                if a in labels[i] and b in labels[i]:
                    regs[r] = labels[i][a] | labels[i][b]
                continue
            source = reg_source(code[i], r)
            if source is None:
                continue
            src, k = source
            offsets = [-depths[i]] if src == 31 else labels[i].get(src, ())
            if offsets:
                regs[r] = frozenset(off+k for off in offsets)
        for dst in children[i]:
            old = labels[dst]
            if old is None:
                new = regs
            else:
                merged = {r: current | regs[r] for r, current in old.items() if r in regs}
                # Dropping an unbounded register is safe. Each retained alias is checked
                # on every backedge by the Lean certificate.
                new = {r: offsets for r, offsets in merged.items() if len(offsets) <= 4}
            if new != old:
                labels[dst] = new
                work.append(dst)
    return labels


def candidate(start, code, entries, imports, probes, already):
    depths, parents, _, owns = analyze(start, code, entries, imports, probes, {})
    labels = possibilities(code, parents, depths)
    need, stores = [set() for _ in code], []
    for i, w in enumerate(code):
        if start+4*i in already or proposed_kind(w) != 'indirect':
            continue
        shape = immediate_store(w)
        if shape is None:
            continue
        base, off, width = shape
        options = labels[i].get(base)
        if options and max(options)+off+width <= (-8 if owns else 0):
            stores.append(dict(pc=start+4*i, word=w, base=base, offset=off, width=width, origins=sorted(options)))
            need[i].add(base)
    if not stores:
        return [], None
    work = deque((i,r) for i,rs in enumerate(need) for r in rs)
    while work:
        i, r = work.popleft()
        for pred in parents[i]:
            origins = choices(code[pred], r) or (reg_source(code[pred], r)[0],)
            for src in origins:
                if src != 31 and src not in need[pred]:
                    require(src in labels[pred], 'missing reaching stack alias')
                    need[pred].add(src)
                    work.append((pred,src))
    facts = ['[' + ','.join(f'({r},{sorted(labels[i][r])})' for r in sorted(rs)) + ']' for i, rs in enumerate(need)]
    wrows = ','.join(f'({start+4*i},{w})' for i,w in enumerate(code))
    srows = ','.join('⟨{pc},{word},{base},{offset},{width},{origins}⟩'.format(**s) for s in stores)
    source = [f'namespace Aliases{start}', 'open Norito.Release.SlotArguments Norito.Release.SlotStackAliases',
        'def depth (p : Nat) : Nat := ' + lean_lookup(runs(start, depths)),
        f'def f : Body := ⟨{start},{start+4*len(code)},[{wrows}],depth,fun _ => []⟩',
        'def facts (p : Nat) : FactSet := ' + lean_lookup(runs(start, facts)),
        f'def owns := {str(owns).lower()}', f'def stores : List Store := [{srows}]',
        'theorem first : facts f.start = [] ∧ f.depth f.start = 0 := by decide +kernel',
        'theorem edges : f.code.all (Norito.Release.SlotStackAliases.rowOK env f facts) = true := by decide +kernel',
        'theorem spans : stores.all (Norito.Release.SlotStackAliases.siteOK f facts owns) = true := by decide +kernel',
        '''theorem savedBytes {s d roots regs top} {a b : Int → BitVec 8}
    (site : s ∈ stores) (run : AliasRun env f roots ⟨s.pc,d⟩ regs)
    (mapped : ∀ off ∈ s.origins, 0 ≤ roots 31+off+s.offset ∧ roots 31+off+s.offset < 2^64)
    (effect : let addr : Int := (regs s.base + BitVec.ofInt 64 s.offset).toNat
              Norito.Release.LinkSlotMemory.writesWithin a b addr (addr+s.width))
    (frame : roots 31 + Norito.Release.LinkSlotMemory.limit owns ≤ top-8) :
    Norito.Release.LinkSlotMemory.savedBytes a b top :=
  Norito.Release.SlotStackAliases.intact first edges (List.all_eq_true.mp spans _ site) run mapped effect frame''',
        '#print axioms savedBytes', f'end Aliases{start}']
    return stores, '\n'.join(source)


def run(image, direct, arguments, out):
    direct, arguments, out = direct.resolve(), arguments.resolve(), out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    report = json.loads((arguments/'link-slot-arguments.json').read_bytes())
    require(report['image_sha256']==sha(image.data), 'wrong argument candidate')
    search = [out, arguments, direct]
    model = compile_module(out, 'SlotStackAliases', (HERE/'link_slot_memory_aliases.lean.inc').read_text(), search)
    entries = set(image.starts)
    imports, probes = linkage(image)
    already = {s['pc'] for r in report['routines'] for s in r['writes']}
    decls = ['import SlotArgumentEnv','import SlotStackAliases','open SlotArgumentImage',
             'set_option maxRecDepth 65536','set_option maxHeartbeats 8000000']
    result = []
    for start in sorted(entries):
        stores, source = candidate(start, words(image._function_bytes(start)), entries, imports, probes, already)
        if source:
            decls.append(source)
            result.append(dict(start=start, stores=stores))
    proof = compile_module(out, 'LinkedStackAliases', '\n'.join(decls)+'\n', search)
    receipt = dict(image_sha256=report['image_sha256'], model_sha256=model, proof_sha256=proof,
                   routines=result, additional_store_pcs=sorted(s['pc'] for r in result for s in r['stores']))
    write_json(out/'link-slot-aliases.json', receipt)
    return receipt


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ('image','direct','arguments','out'):
        parser.add_argument(key, type=Path)
    args = parser.parse_args()
    report = run(Image(args.image), args.direct, args.arguments, args.out)
    print(len(report['additional_store_pcs']), len(report['routines']))
