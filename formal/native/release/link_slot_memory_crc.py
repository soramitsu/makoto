"""Prove CRC64 SIMD copy and scalar edge stores stay in the caller's destination."""
import argparse
from collections import deque
from dataclasses import dataclass
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import crc64_edges as edges
from crc16 import Offset
from crc64_machine import branch_target, loops, reductions, residual_groups
from flow import words
from macho import Image, require
from norito import sha, write_json
from release.acyclic_progress import compile_module
from release.link_slot_memory import proposed_kind

SYMBOL = '_mk_crc64_xz_copy'
MAX = (1 << 64) - 1


def project(pc, w):
    rd, rn, k = w & 31, (w >> 5) & 31, (w >> 10) & 4095
    hi = w & 0xffc00000
    target = branch_target(pc, w)
    if target is not None:
        return ('jump', target) if w >> 26 == 5 else ('branch', w & 15, target)
    if hi == 0xf1000000:
        return ('tmpSub' if rd == 15 else 'cmpLeft' if rn == 13 else 'cmpTemp', k)
    if hi == 0x91000000 and rd == 11:
        return ('advance', k)
    if hi == 0xd1000000 and rd == 13:
        return ('consume', k)
    if w == 0xaa0f03ed:
        return ('fromTemp',)
    if w & 0xff800000 in (0xd2800000, 0xf2800000) and rd == 15:
        return ('forget',)
    if proposed_kind(w) == 'indirect':
        require(rn == 11, 'vector store changed destination')
        if hi == 0xad000000:
            return ('store', pc, ((w >> 15) & 127) * 16, 32, 0)
        if hi == 0x3d800000:
            return ('store', pc, k * 16, 16, 0)
        require(hi == 0x3c800000, 'unsupported SIMD store')
        return ('store', pc, 0, 16, 16)
    return None  # The independent Lean decoder must affirm each omitted word.


@dataclass(frozen=True)
class Bounds:
    lo: int
    hi: int
    temp: int | None = None  # Known temporary is the remaining count plus this signed offset.

    def union(self, other):
        return Bounds(min(self.lo, other.lo), max(self.hi, other.hi),
                      self.temp if self.temp == other.temp else None)


def successors(initial, ops, fall):
    lo, hi, temp = initial.lo, initial.hi, initial.temp
    diff = None
    spent, left_change = 0, 0
    for tag, *args in ops:
        if tag in ('tmpSub', 'cmpLeft', 'cmpTemp'):
            offset = temp if tag == 'cmpTemp' else 0
            require(offset is not None, 'unsigned comparison uses an unknown temporary')
            diff = offset - args[0]
            if tag == 'tmpSub':
                temp = diff
        if tag == 'forget':
            temp = None
        if tag == 'store':
            spent += args[3]
        if tag == 'advance':
            spent += args[0]
        if tag in ('consume', 'fromTemp'):
            change = -args[0] if tag == 'consume' else temp
            require(change is not None, 'unknown remaining count at copy cursor adjustment')
            left_change += change
            lo, hi = lo + change, hi + change
            if temp is not None:
                temp -= change
            if diff is not None:
                diff -= change
    require(spent + left_change == 0, 'unbalanced cursor and remaining count at branch')
    if ops and ops[-1][0] == 'jump':
        return [(ops[-1][1], Bounds(lo, hi, temp))]
    if not ops or ops[-1][0] != 'branch':
        return [(fall, Bounds(lo, hi, temp))]
    _, cc, dst = ops[-1]
    require(diff is not None and cc in (3, 8, 9), 'unsupported copy-loop predicate')
    cut = -diff - (cc == 3)
    below, above = Bounds(lo, min(hi, cut), temp), Bounds(max(lo, cut + 1), hi, temp)
    return [(q, x) for q, x in ((dst, above if cc == 8 else below), (fall, below if cc == 8 else above))
            if x.lo <= x.hi]


def get_blocks(code, first, stop):
    leaders = {first, stop}
    for pc in range(first, stop):
        dst = branch_target(pc, code[pc])
        if dst is not None:
            require(first <= dst <= stop, 'branch exits copying vector phase')
            leaders.update((pc + 1, dst))
    groups = {}
    starts = sorted(leaders)
    for at, end in zip(starts, starts[1:]):
        ops = [op for i in range(at, end) if (op := project(i, code[i])) is not None]
        groups[at] = end, ops
    bounds = {first: Bounds(0, MAX)}
    queue = deque([first])
    while queue:
        at = queue.popleft()
        if at != stop:
            end, ops = groups[at]
            for dst, state in successors(bounds[at], ops, end):
                merged = state.union(bounds[dst]) if dst in bounds else state
                if bounds.get(dst) != merged:
                    bounds[dst] = merged
                    queue.append(dst)
    require(set(bounds) == leaders and 0 <= bounds[stop].lo <= bounds[stop].hi < 16,
            'scalar exit lacks the complete 0..15 residual bound')
    return groups, bounds


def vector_proof(code, first, stop):
    groups, bounds = get_blocks(code, first, stop)
    lines = ['import CrcCopySlotModel', 'namespace CrcVector', 'open Norito.Release.CrcSlot',
             'set_option maxHeartbeats 2000000', 'set_option maxRecDepth 32768',
             'set_option linter.unusedSimpArgs false', 'def inv (p : Nat) (n : Int) (s : St) : Prop :=',
             '  0 ≤ s.used ∧ s.used+s.left=n ∧ match p with']
    for at, state in sorted(bounds.items()):
        tmp = '' if state.temp is None else f' ∧ s.temp = s.left+({state.temp})'
        lines.append(f'  | {at} => {state.lo} ≤ s.left ∧ s.left ≤ {state.hi}{tmp}')
    lines += ['  | _ => False', 'def body : Nat → Option (Nat × List Op)']
    for at, (end, ops) in groups.items():
        val = ','.join('.' + ' '.join(map(str, op)) for op in ops)
        lines.append(f'  | {at} => some ({end},[{val}])')
    lines += ['  | _ => none', 'def law (p end_ : Nat) (ops : List Op) := ∀ (n : Int) (s : St) (h : Nat → Int),',
              '  inv p n s → safe n s h ops ∧ inv (next end_ s h ops) n (advance s h ops)']
    for at, (end, ops) in groups.items():
        nums = ','.join(map(str, code[at:end]))
        lines += [f'theorem raw{at} : ((project {at} [{nums}]).map (fun ops => ({end},ops))) = body {at} := by decide +kernel',
                  f'theorem local{at} : law {at} {end} ((body {at}).get!.2) := by',
                  '  intro n s h ok', '  obtain ⟨d,r,t,f⟩ := s', '  simp only [inv] at ok',
                  '  simp only [body,Option.get!_some, safe,admissible,advance,next,applyOp,List.length_cons,List.length_nil]','  try simp only [Nat.reduceBEq, ↓reduceIte, Bool.false_eq_true, not_false_eq_true] at *',
                  '  all_goals first | (simp [inv,limit] at *; omega) | (split <;> simp_all [inv,limit] <;> omega)']
    cases = ' ∨ '.join(f'p = {at}' for at in groups)
    lines += ['theorem laws {p e ops} (hit : body p = some (e,ops)) : law p e ops := by',
              f'  have known : {cases} := by unfold body at hit; split at hit <;> simp_all',
              '  rcases known with ' + ' | '.join(['rfl'] * len(groups))]
    for at in groups:
        lines += [f'  · simp only [body,Option.some.injEq,Prod.mk.injEq] at hit; rcases hit with ⟨rfl,rfl⟩; exact local{at}']
    lines += [f'inductive Run (n : Int) : Nat → St → Prop where',
              f'  | entry (d r t f : Int) (positive : 0 ≤ d ∧ 0 ≤ r ∧ r ≤ limit) (length : d+r=n) : Run n {first} ⟨d,r,t,f⟩',
              '  | step (prior : Run n p s) (atBlock : body p = some (e,ops)) (h : Nat → Int) :',
              '    Run n (next e s h ops) (advance s h ops)',
              'theorem invariant {n p s} (run : Run n p s) : inv p n s := by',
              '  induction run with',
              '  | entry d r t f positive length => exact ⟨positive.1,length,positive.2⟩',
              '  | step prior hit h ih => exact (laws hit _ _ _ ih).2',
              f'theorem residual {{n s}} (run : Run n {stop} s) : 0 ≤ s.left ∧ s.left < 16 ∧ s.used+s.left=n := by',
              '  have valid := invariant run; simp [inv] at valid; omega',
              'theorem savedBytes {p n s e ops} (run : Run n p s) (hit : body p = some (e,ops))',
              '    (h : Nat → Int) {pc off width} (member : (pc,off,width) ∈ events s h ops)',
              '    {base top : Int} {a b : Int → α} (loan : base+n ≤ top-8 ∨ top ≤ base)',
              '    (effect : Norito.Release.LinkSlotMemory.writesWithin a b (base+off) (base+off+width)) :',
              '    Norito.Release.LinkSlotMemory.savedBytes a b top :=',
              '  savedAt ((laws hit _ _ _ (invariant run)).1) member loan effect',
              '#print axioms invariant', '#print axioms savedBytes', '#print axioms residual', 'end CrcVector']
    stores = {op[1] for _, ops in groups.values() for op in ops if op[0] == 'store'}
    return '\n'.join(lines) + '\n', stores, len(groups)


def scalar_proof(image, address, blocks, finishes):
    traces = []

    class Trace(edges.CPU):
        def __init__(self, *args):
            super().__init__(*args)
            self.events = []
            self.kind = None
            self.size = self.x[2]
            self.copy = self.x[0] != 0
            traces.append(self)

        def step(self):
            if self.kind is None:
                self.kind = 'tail' if self.pc != 0 else 'long' if isinstance(self.size, edges.Long) else 'short'
            self.at = self.pc
            super().step()

        def access(self, addr, size, rd, load, vector=False):
            if not load:
                w = self.words[self.at]
                root = self.x[(w >> 5) & 31]
                require(isinstance(root, Offset) and root.name == 'dst', 'scalar CRC store lost destination')
                indexed = (w & 0xffe0fc00) == 0xf8206800
                index = self.x[(w >> 16) & 31] if indexed else 0
                value = self.v[rd] if vector else edges.zext(self.x[rd], 64)
                require(value[:8*size] == self.data[8*addr.delta:8*(addr.delta+size)],
                        'scalar copy stores differ from the corresponding source byte forms')
                self.events.append((self.at, w, root.delta, index, addr.delta, size))
            return super().access(addr, size, rd, load, vector)

    edges.check(image, SYMBOL, blocks, finishes, cpu_type=Trace)
    require(len(traces) == 96, 'missing scalar prefix, tail, copy, or checksum mode')
    sources = ['import CrcCopySlotModel', 'namespace CrcEdges', 'open Norito.Release.LinkSlotMemory',
               'open Norito.Native.Flow (bits)', 'set_option maxRecDepth 65536',
               'structure Store where', '  pc : Nat', '  word : Nat', '  root : Int',
               '  index : Int', '  off : Int', '  width : Nat', '  deriving DecidableEq',
               'def checked (minimum : Nat) (s : Store) : Bool :=',
               '  let addrOK := match decodeWrite s.word with',
               '    | some (.immediate r k w) => r == bits s.word 5 5 && s.off == s.root+k && s.width == w',
               '    | some (.indexed r i w) => r == bits s.word 5 5 && i == bits s.word 16 5 &&',
               '      s.word &&& 0xffe0fc00 == 0xf8206800 && s.off == s.root+s.index && s.width == w',
               '    | _ => false',
               '  addrOK && decide (0 ≤ s.off ∧ s.off+s.width ≤ minimum)',
               'theorem survives {minimum : Nat} {s : Store} (ok : checked minimum s = true)',
               '    {base n top : Int} (valid : minimum ≤ n) (loan : base+n ≤ top-8 ∨ top ≤ base)',
               '    {a b : Int → α} (effect : writesWithin a b (base+s.off) (base+s.off+s.width)) : savedBytes a b top := by',
               '  have h := (Bool.and_eq_true_iff.mp ok).2',
               '  have fit : 0 ≤ s.off ∧ s.off+s.width ≤ minimum := of_decide_eq_true h',
               '  apply inLoan effect (lo := base) (hi := base+n) _ loan; omega']
    stores, seen = set(), set()
    cases = []
    rows = set()
    for tr in traces:
        residue = tr.size.residue if isinstance(tr.size, edges.Long) else tr.size
        minimum = (16 if tr.kind == 'long' else 0) + residue
        key = tr.kind, residue, tr.copy
        require(key not in seen, 'duplicate scalar CRC case')
        seen.add(key)
        require(tr.copy or not tr.events, 'checksum-only mode writes destination')
        stores.update(r[0] for r in tr.events)
        rows.update((minimum, *r) for r in tr.events)
        cases.append(dict(phase=tr.kind, residue=residue, copy=tr.copy, minimum=minimum,
                          stores=[[address+4*r[0],r[4],r[5]] for r in tr.events]))
    entries = [f'({n},⟨{pc},{w},{root},{idx},{off},{width}⟩)' for n,pc,w,root,idx,off,width in sorted(rows)]
    sources += ['def actual : List (Nat × Store) := [' + ','.join(entries) + ']',
                'theorem checkedStores : actual.all (fun r => checked r.1 r.2) = true := by decide +kernel',
                'theorem savedBytes {k s} (physical : (k,s) ∈ actual) {base n top : Int}',
                '    (valid : k ≤ n) (loan : base+n ≤ top-8 ∨ top ≤ base)',
                '    {a b : Int → α} (effect : writesWithin a b (base+s.off) (base+s.off+s.width)) :',
                '    Norito.Release.LinkSlotMemory.savedBytes a b top :=',
                '  survives (List.all_eq_true.mp checkedStores _ physical) valid loan effect',
                '#print axioms checkedStores', '#print axioms savedBytes', 'end CrcEdges']
    return '\n'.join(sources) + '\n', stores, cases


def run(image, direct, out):
    out = out.resolve()
    out.mkdir(exist_ok=True, parents=True)
    search = [out, direct.resolve()]
    start, data = image.symbol(SYMBOL)
    code = words(data)
    blocks, finishes = loops(data), reductions(data)
    mini, bridges = residual_groups(data, blocks)
    edges.check_middle(code, blocks, finishes, mini, bridges, False)
    first = next(b for b in blocks if b.copy)
    stop = next(r for r in finishes if r.first > first.end and r.kind == 'barrett')
    end = stop.first + len(stop.words)
    vector, vector_stores, nblocks = vector_proof(code, first.first, end)
    scalar, scalar_stores, cases = scalar_proof(image, start, blocks, finishes)
    all_stores = {i for i,w in enumerate(code) if proposed_kind(w) == 'indirect'}
    require(not (scalar_stores & vector_stores) and vector_stores | scalar_stores == all_stores,
            'unverified store in linked CRC function')
    theorems = {}
    for name, source in [('CrcCopySlotModel',(HERE/'link_slot_memory_crc.lean.inc').read_text()),
                         ('CrcCopyVector',vector),('CrcCopyEdges',scalar)]:
        theorems[name] = compile_module(out, name, source, search)
    report = dict(image_sha256=sha(image.data), start=start, symbol=SYMBOL, function_words=len(code),
                  indirect_store_pcs=sorted(start+4*i for i in all_stores),
                  vector_stores=len(vector_stores), scalar_stores=len(scalar_stores),
                  vector_instructions=end-first.first, vector_blocks=nblocks, scalar_classes=len(cases),
                  scalar_paths=cases, theorems=theorems,
                  domain='Stable nonwrapping source; non-null writable destination disjoint from the saved word when copying; PMULL and Darwin AArch64.')
    write_json(out/'link-slot-crc-copy.json', report)
    return report


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ('image', 'direct', 'out'):
        parser.add_argument(arg, type=Path)
    args = parser.parse_args()
    report = run(Image(args.image), args.direct, args.out)
    print(report['vector_stores'], report['scalar_stores'], report['scalar_classes'])
