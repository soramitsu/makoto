"""Bind the CRC64 helper's physical copy and returned checksum to one caller memory."""
import argparse
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from crc64_machine import loops, reductions, residual_groups
from flow import words
from macho import Image, require
from norito import sha, write_json
from release.acyclic_progress import compile_module
from core_binding import run_checker, encoded
from release.link_slot_memory_crc import SYMBOL, get_blocks


def physical_lanes(raw, blocks):
    mini, _ = residual_groups(raw, blocks)
    facts = dict(
        blocks=[[b.copy, b.first, len(b.init), len(b.words), len(b.merge), b.residual_skip] for b in blocks],
        mini=[[m.copy, m.absorb, m.first, m.count] for m in mini],
        finals=[[i, r.first] for i, r in enumerate(reductions(raw)) if r.kind == 'barrett'],
    )
    return run_checker('release/crc_bindings', ['lanes'], [
        raw, encoded(facts), (HERE/'crc_bindings/lanes.lean.inc').read_bytes()
    ]).decode()


def vector_binding(code, first, stop):
    groups, _ = get_blocks(code, first, stop)
    # Credits are inferred solely from the actual contiguous source-offset stores
    # and cursor increments. Divergent predecessors must agree on this invariant.
    credit = {first: 0}
    todo = [first]
    while todo:
        pc = todo.pop()
        if pc == stop:
            continue
        fall, ops = groups[pc]
        copied, moved = credit[pc], 0
        for tag, *args in ops:
            if tag == 'store':
                _, off, width, post = args
                require(moved+off == copied, 'hole or reordering in credited vector copy')
                copied += width
                moved += post
            if tag == 'advance':
                moved += args[0]
        delta = copied-moved
        require(delta >= 0, 'raw CRC cursors outran copied prefix')
        targets = ([ops[-1][1]] if ops and ops[-1][0] == 'jump' else
                   [ops[-1][2],fall] if ops and ops[-1][0] == 'branch' else [fall])
        for target in targets:
            if target in credit:
                require(credit[target] == delta, 'inconsistent written prefix at CFG join')
            else:
                credit[target] = delta
                todo.append(target)
    lines = ['import CrcCopyVector', 'import CrcCopyMemory', 'namespace CrcBytes',
             'open Norito.Release.CrcSlot Norito.Release.CrcCopy',
             'set_option maxHeartbeats 3000000', 'set_option maxRecDepth 65536',
             'set_option linter.unusedSimpArgs false', 'def credit : Nat → Nat']
    lines += [f'  | {p} => {k}' for p,k in sorted(credit.items()) if k]
    lines += ['  | _ => 0', 'def code : Nat → Option (List Nat × Transfer)']
    for pc, (end, ops) in groups.items():
        advance, rows = 0, []
        for tag, *args in ops:
            if tag == 'advance':
                advance += args[0]
            elif tag == 'store':
                at, off, width, post = args
                rows.append(f'({at},{advance+off},{width})')
                advance += post
        vals = ','.join(map(str, code[pc:end]))
        lines.append(f'  | {pc} => some ([{vals}],⟨{advance},[{",".join(rows)}]⟩)')
    lines += ['  | _ => none',
              'def qualified (p : Nat) (raw : List Nat) (io : Transfer) (e : Nat) (ops : List Op) :=',
              '  transfer p raw = some io ∧ project p raw = some ops ∧ e=p+raw.length ∧',
              '    ∀ (n : Int) (s : St) (h : Nat → Int), CrcVector.inv p n s →',
              '      contiguous (credit p) io.writes = some (io.advance+credit (next e s h ops)) ∧',
              '      (advance s h ops).used = s.used+io.advance ∧',
              '      s.used+(io.advance+credit (next e s h ops)) ≤ n']
    for pc, (end, _) in groups.items():
        prefix = f'((code {pc}).get!)'
        lines += [f'theorem raw{pc} : qualified {pc} {prefix}.1 {prefix}.2 {end} ((CrcVector.body {pc}).get!).2 := by',
                  '  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩',
                  '  intro n s h ok; obtain ⟨d,r,t,f⟩ := s',
                  '  simp only [CrcVector.inv] at ok',
                  '  simp only [code,CrcVector.body,Option.get!_some,advance,next,applyOp,List.length_nil,List.length_cons]',
                  '  try simp only [Nat.reduceBEq, ↓reduceIte, Bool.false_eq_true, not_false_eq_true] at *',
                  '  all_goals first | (simp [credit,contiguous,limit] at *; omega) |',
                  '    (split <;> simp_all [credit,contiguous,limit] <;> omega)']
    alternatives = ' ∨ '.join(f'p = {pc}' for pc in groups)
    lines += ['theorem admits {p e ops raw io} (src : code p = some (raw,io))',
              '    (dst : CrcVector.body p = some (e,ops)) : qualified p raw io e ops := by',
              f'  have known : {alternatives} := by unfold code at src; split at src <;> simp_all',
              '  rcases known with ' + ' | '.join('rfl' for _ in groups)]
    for pc in groups:
        lines += [f'  · simp only [code,CrcVector.body,Option.some.injEq,Prod.mk.injEq] at src dst',
                  f'    rcases src with ⟨rfl,rfl⟩; rcases dst with ⟨rfl,rfl⟩; exact raw{pc}']
    lines += [
        'inductive Run (orig : Mem) (src dst n stack stackSize : Int) : Nat → St → Mem → Prop where',
        '  | entry (s : St) (m : Mem)',
        f'      (count : CrcVector.Run n {first} s)',
        f'      (initial : Good orig m src dst n stack stackSize s.used) : Run orig src dst n stack stackSize {first} s m',
        '  | step (prior : Run orig src dst n stack stackSize p s m)',
        '      (rawWords : code p = some (raw,io)) (countBlock : CrcVector.body p = some (e,ops))',
        '      (h : Nat → Int) : Run orig src dst n stack stackSize (next e s h ops)',
        '        (advance s h ops) (writeAll m src dst s.used io.writes)',
        'theorem invariant {orig src dst n stack stackSize p s m} (run : Run orig src dst n stack stackSize p s m)',
        '    (apart : src+n ≤ dst ∨ dst+n ≤ src) :',
        '    CrcVector.Run n p s ∧ Good orig m src dst n stack stackSize (s.used+credit p) := by',
        '  induction run with',
        '  | entry s m counts initial => exact ⟨counts,by simpa [credit] using initial⟩',
        '  | step prior rawWords countBlock h ih =>',
        '    obtain ⟨counts,copied⟩ := ih',
        '    have checked := admits rawWords countBlock',
        '    have facts := checked.2.2.2 _ _ h (CrcVector.invariant counts)',
        '    refine ⟨.step counts countBlock h,?_⟩',
        '    rw [facts.2.1,Int.add_assoc,← Int.natCast_add]',
        '    apply grow copied apart (CrcVector.invariant counts).1 facts.1 facts.2.2',
        f'theorem exit {{orig src dst n stack stackSize s m}} (run : Run orig src dst n stack stackSize {stop} s m)',
        '    (apart : src+n ≤ dst ∨ dst+n ≤ src) :',
        '    Good orig m src dst n stack stackSize s.used ∧ 0 ≤ s.left ∧ s.left < 16 ∧ s.used+s.left=n := by',
        '  obtain ⟨counts,copied⟩ := invariant run apart',
        '  exact ⟨by simpa [credit] using copied,CrcVector.residual counts⟩',
        '#print axioms invariant', '#print axioms exit', 'end CrcBytes']
    return '\n'.join(lines) + '\n'


def scalar_binding(rows, address):
    """Emit every scalar path's ordered stores, retaining the raw PC in word units."""
    lines = ['import CrcCopyBytes', 'namespace CrcScalarBytes',
             'open Norito.Release.CrcCopy', 'set_option maxRecDepth 65536',
             'inductive Phase | short | long | tail deriving DecidableEq',
             'def rows : Phase → Bool → Nat → Option (List (Nat × Nat × Nat))']
    for row in rows:
        events = ','.join(f'({(p-address)//4},{offset},{width})' for p,offset,width in row['stores'])
        mode = str(row['copy']).lower()
        lines.append(f'  | .{row["phase"]}, {mode}, {row["residue"]} => some [{events}]')
    lines += ['  | _, _, _ => none',
              'def width (p : Phase) (r : Nat) : Nat := if p = .long then 16 else r',
              'theorem complete (p : Phase) (copy : Bool) (r : Fin 16) :',
              '   (rows p copy r).any (fun rs => covered 0 rs == some (if copy then width p r else 0) &&',
              '     (copy || rs.isEmpty)) = true := by',
              '  cases p <;> cases copy <;> revert r <;> decide +kernel',
              'theorem copied {orig m src dst n stack stackSize used p r rs}',
              '    (good : Good orig m src dst n stack stackSize used)',
              '    (apart : src+n ≤ dst ∨ dst+n ≤ src) (positive : 0 ≤ used)',
              '    (edge : rows p true r = some rs) (small : r < 16)',
              '    (bound : used+width p r ≤ n) :',
              '    Good orig (writeAll m src dst used rs) src dst n stack stackSize (used+width p r) := by',
              '  have cov := complete p true ⟨r,small⟩',
              '  simp [edge] at cov',
              '  exact growCovered (before := 0) (by simpa using good) apart positive cov bound',
              '#print axioms complete', '#print axioms copied', 'end CrcScalarBytes']
    return '\n'.join(lines)+'\n'


def scalar_forms(image, blocks, finishes):
    import crc64_edges as edges
    packets = {}

    class Trace(edges.CPU):
        def run(self, stops=()):
            kind = 'tail' if self.pc else 'long' if isinstance(self.x[2], edges.Long) else 'short'
            copy = 13 in self.x if kind == 'tail' else bool(self.x[0])
            size = self.x[13 if copy else 11] if kind == 'tail' else self.x[2]
            residue = size.residue if isinstance(size, edges.Long) else size
            super().run(stops)
            digest = edges.crc(edges.zext(0,64),self.v[1]) if kind == 'long' else edges.zext(self.x[0],64)
            length = (residue if residue >= 8 else 16) if kind == 'long' else residue
            def coefficient(i):
                return sum(((form >> i) & 1) << j for j, form in enumerate(digest))
            used = 1+64+8*length
            require(all(form >> used == 0 for form in digest), 'CRC edge read a byte beyond its symbolic prefix')
            leaf = [coefficient(0)]
            for i in reversed(range(length)):
                leaf.append([coefficient(65+i*8+j) for j in range(8)])
            if kind == 'tail':
                leaf.append([coefficient(1+j) for j in range(64)])
            else:
                require(not any(coefficient(1+j) for j in range(64)), 'unexpected free seed input')
            packets[copy,kind,residue] = leaf
    edges.check(image, SYMBOL, blocks, finishes, cpu_type=Trace)
    require(len(packets) == 96, 'incomplete scalar return or initial Q1 residue')
    for (copy,kind,r),packet in packets.items():
        require(packet == packets[not copy,kind,r], 'copying and read-only registers differ')
    return {(kind,r):packet for (copy,kind,r),packet in packets.items() if copy}


def scalar_registers(packets):
    lines = ['import CrcAffine', 'import CrcScalarBytes', 'namespace CrcEdgeRegs', 'open CrcScalarBytes CrcAffine',
             'set_option maxRecDepth 65536','set_option maxHeartbeats 6000000',
             'def size (p : Phase) (r : Nat) := if p = .long ∧ r < 8 then 16 else r',
             'def observed : Phase → Nat → Forms']
    for (phase,r), (constant,*columns) in sorted(packets.items()):
        rows = ','.join('['+','.join(hex(c) for c in group)+']' for group in columns)
        lines.append(f'  | .{phase}, {r} => ⟨{constant},[{rows}]⟩')
    lines += ['  | _,_ => default',
              'theorem registersMatch (p : Phase) (r : Fin 16) : observed p r = packet (p = .tail) (p ≠ .long) (size p r) := by',
              '  cases p <;> revert r <;> decide +kernel',
              'def register (p : Phase) (r : Nat) (seed : BitVec 64) (xs : List Byte) :=',
              '  (observed p r).eval (xs.reverse.map (·.setWidth 64) ++ (if p = .tail then [seed] else []))',
              'theorem result (p : Phase) (r : Fin 16) (seed : BitVec 64) (xs : List Byte) (len : xs.length = size p r) :',
              '    register p r seed xs = let v := xs.foldl Makoto.Crc64Fold.byteUpdate (if p = .tail then seed else ~~~0)',
              '                           if p = .long then v else ~~~v := by',
              '  unfold register; rw [registersMatch,← len]',
              '  have law := correct (decide (p = .tail)) (decide (p ≠ .long)) seed xs',
              '  cases p <;> simpa using law',
              '#print axioms registersMatch', '#print axioms result', 'end CrcEdgeRegs']
    return '\n'.join(lines)+'\n'


def lane_blocks(raw, blocks, finishes):
    from crc64_machine import branch_target, residual_groups
    code = words(raw)
    small, _ = residual_groups(raw, blocks)
    lines = ['import CrcLaneStep', 'namespace CrcLaneImage', 'open CrcLanes',
             'def block : Nat → Option (Action × List Nat)']
    bounds = {}
    for b in blocks:
        finish = next(r for r in finishes if r.kind == 'barrett' and r.first > b.end)
        end = finish.first+len(finish.words)
        bounds[b.copy] = b.first,end
        leaders = {b.first,end}
        for i in range(b.first,end):
            dst = branch_target(i,code[i])
            if dst is not None:
                require(b.first <= dst <= end,'nonlocal vector branch')
                leaders.update((i+1,dst))
        starts = sorted(leaders)
        wide = b.first+len(b.init)+len(b.words)
        actions = {starts[1]:('load',7), starts[2]:('load',8),
                   wide:('merge',8), wide+len(b.merge)+3:('absorb',8)}
        loop = branch_target(wide-1, code[wide-1])
        actions[loop] = ('absorb',16)
        for m in small:
            if m.copy == b.copy:
                actions[m.first+(m.absorb and m.count==1)] = ('absorb' if m.absorb else 'merge',m.count)
        inferred = {b.first:0}
        transfers = {}
        for p,q in zip(starts,starts[1:]):
            target = branch_target(q-1,code[q-1])
            kids = ([q] if target is None else [target] if code[q-1]>>26==5 else [target,q])
            action,n = actions.get(p,('hold',0))
            # Q loads actually used by the folded lanes address the same source
            # cursor as the copy model; include split initializers / postindex LDP.
            reads, moved = [],0
            for w in code[p:q]:
                hi = w & 0xffc00000
                if hi in (0x3dc00000,0x3cc00000,0xad400000,0xacc00000):
                    require((w>>5)&31==10,'CRC vector input lost its source cursor')
                    pair = hi in (0xad400000,0xacc00000)
                    post = hi in (0x3cc00000,0xacc00000)
                    offset = 0 if post else ((w>>15)&127 if pair else (w>>10)&4095)*16
                    reads.extend(moved+offset+16*j for j in range(1+pair))
                    if post:
                        moved += ((w>>15)&127)*16 if pair else (w>>12)&511
                if hi == 0x91000000 and (w&1023)==330:
                    moved += (w>>10)&4095
            require(len(reads)==(n if action in ('load','absorb') else 0),
                    f'vector block {p} reads the wrong number of source lanes')
            transfers[p] = (reads,moved,kids)
            tag = f'.{action} {n}' if n else '.hold'
            lines.append(f'  | {p} => some ({tag},[{",".join(map(str,kids))}])')
        queue = [b.first]
        while queue:
            p = queue.pop()
            if p == end:
                continue
            reads,moved,kids = transfers[p]
            # The load schedule may interleave high and low contiguous chunks.
            require(sorted(reads)==list(range(inferred[p],inferred[p]+16*len(reads),16)),
                    f'vector checksum reads miss or repeat a physical interval at {p}')
            credit = inferred[p]+16*len(reads)-moved
            for q in kids:
                if q in inferred:
                    require(inferred[q]==credit,'inconsistent checksum read frontier at CFG join')
                else:
                    inferred[q] = credit
                    queue.append(q)
        require(inferred[end]==0 and set(inferred)==leaders,'incomplete vector read interval')
    lines += ['  | _ => none']
    for copy,mode in ((True,'copy'),(False,'read')):
        p,q = bounds[copy]
        lines += [f'def {mode}Entry : Nat := {p}', f'def {mode}Exit : Nat := {q}']
    lines += ['end CrcLaneImage']
    return '\n'.join(lines)+'\n'


def store_mutations(code, first, stop):
    groups,_ = get_blocks(code,first,stop)
    lines = ['import CrcCopyBytes','open Norito.Release.CrcCopy','set_option maxRecDepth 65536','namespace CrcStoreMutants']
    tests = {}
    for p,(q,ops) in groups.items():
        for i in range(p,q):
            w = code[i]
            hi = w & 0xffc00000
            if hi == 0x3d800000:
                tests.setdefault('wrongSourceQ', (p,q,i,w ^ 1))
                tests.setdefault('wrongDestinationOffset', (p,q,i,w ^ 1024))
            if hi == 0xad000000:
                tests.setdefault('wrongSecondSourceQ', (p,q,i,w ^ 1024))
            if hi == 0x91000000 and w&1023 == 330:
                tests.setdefault('mismatchedCursors', (p,q,i,w ^ 1024))
    require(len(tests)==4,'missing store mutation target')
    for name,(p,q,i,bad) in tests.items():
        ws = list(code[p:q])
        ws[i-p] = bad
        lines += [f'theorem {name} : transfer {p} [{",".join(map(str,ws))}] ≠ some ((CrcBytes.code {p}).get!).2 := by decide +kernel']
    lines += ['end CrcStoreMutants']
    return '\n'.join(lines)+'\n', [{"name":name,"pc_index":r[2]} for name,r in tests.items()]


def result_module(out, direct, machine, image, copy_report, checksum_report):
    from flow import PIN
    address,raw = image.symbol(SYMBOL)
    code = words(raw)
    digest = sha(image.data)
    require(all(row['image_sha256'] == digest and row['symbol'] == SYMBOL
                for row in (copy_report,checksum_report)), 'inconsistent CRC release image')
    require(copy_report['function_words'] == checksum_report['whole_routine_words'] == len(code),
            'CRC projection does not cover whole function')
    blocks,finishes = loops(raw),reductions(raw)
    first = next(b for b in blocks if b.copy)
    end = next(r for r in finishes if r.first > first.end and r.kind == 'barrett')
    stop = end.first+len(end.words)
    mutations,sites = store_mutations(code,first.first,stop)
    search = [out,direct,machine,PIN/'.lake/build/lib/lean']
    cases = scalar_forms(image,blocks,finishes)
    modules = {}
    for name,source in [
        ('CrcCopyMemory',(HERE/'crc64_memory.lean.inc').read_text()),
        ('CrcCopyBytes',vector_binding(code,first.first,stop)),
        ('CrcScalarBytes',scalar_binding(copy_report['scalar_paths'],address)),
        ('CrcAffine',(HERE/'crc64_memory_affine.lean.inc').read_text()),
        ('CrcEdgeRegs',scalar_registers(cases)),
        ('CrcLaneStep',(HERE/'crc64_memory_lane.lean.inc').read_text()),
        ('CrcLaneImage',lane_blocks(raw,blocks,finishes)),
        ('CrcLaneDecode',physical_lanes(raw,blocks)),
        ('CrcCopyResult',(HERE/'crc64_memory_result.lean.inc').read_text()),
        ('CrcStoreMutants',mutations)]:
        modules[name] = compile_module(out,name,source,search)
    receipt = dict(image_sha256=digest, symbol=SYMBOL, address=address, function_words=len(code),
                   modules=modules, module_sha256={k:sha((out/(k+'.olean')).read_bytes()) for k in modules},
                   machine_sha256=sha((machine/'Crc64Image.olean').read_bytes()),
                   physical_lane_blocks=3*len(blocks)+len(residual_groups(raw,blocks)[0]),
                   barrett_exits=sum(r.kind=='barrett' for r in finishes),
                   scalar_classes=2*len(cases), vector_blocks=2*copy_report['vector_blocks'],
                   vector_stores=copy_report['vector_stores'], scalar_stores=copy_report['scalar_stores'],
                   machine_mutations=checksum_report['mutation_checks'], copy_mutations=sites,
                   theorem='CrcCopyResult.returned',
                   semantics='Partial correctness of a normally returning block-projected Darwin AArch64 PMULL helper run. Raw scalar affine lifting, control-flow and vector phase extraction are implemented in Python. Lean checks the extracted scalar maps, local instruction contracts, memory origins and composed trace.')
    write_json(out/'crc64-copy-result.json',receipt)
    return receipt


def run(image_path, direct, out):
    import tempfile
    from crc64_machine import check as check_machine
    from release.link_slot_memory_crc import run as check_copy
    image_path,direct,out = (p.resolve() for p in (image_path,direct,out))
    out.mkdir(parents=True,exist_ok=True)
    image = Image(image_path)
    copy_report = check_copy(image,direct,out)
    with tempfile.TemporaryDirectory(dir=out) as tmp:
        machine = Path(tmp)/'machine'
        checksum_report = check_machine(image_path,SYMBOL,True,machine)
        # The caller may rerun a proof in the same directory. The verifier
        # generates all imports from this image before publishing its receipt.
        import shutil
        dest = out/'machine'
        shutil.copytree(machine,dest,dirs_exist_ok=True)
        write_json(dest/'machine.json',checksum_report)
        return result_module(out,direct,dest,image,copy_report,checksum_report)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ('image','direct','out'):
        parser.add_argument(arg,type=Path)
    args = parser.parse_args()
    report = run(args.image,args.direct,args.out)
    print(report['theorem'], report['function_words'], report['scalar_classes'])
