"""Replay native literal fixture returns, including each concrete call's private input slices."""

import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from core_closed import execute
from core_expr import Terms, boolean
from core_stack import StackPointer, stack_read
from flow import linkage, literal, signed, words
from macho import Image, require
from norito import sha, write_json
from release.acyclic_progress import compile_module, get_report
from release.fixture_domains import FixtureDomains


class LiteralInputs(FixtureDomains):
    def invoke(self, dest, regs, get):
        pc = dest - 4 * signed(self.instruction % 2**26, 26)
        name = self.entries[dest][0] if dest != self.cache_entry else self.cache_symbol
        frame = len(regs[-3])
        row = dict(pc=pc, target=dest, callee=name, frame=frame, slices=[])
        ranges = 1 if name == 'literal::prefix_crc' else 2 if name == 'literal::parse' else 3
        for reg in range(ranges):
            desc = regs[reg]
            require(isinstance(desc, StackPointer), 'literal fixture descriptor outside private stack')
            base = stack_read(self.t, regs, desc.offset, 64)
            count = stack_read(self.t, regs, desc.offset + 8, 64).literal
            require(isinstance(base, StackPointer) and count is not None and
                    0 <= base.offset <= frame - count, 'unknown literal fixture slice')
            octets = [stack_read(self.t, regs, base.offset + i, 8).literal for i in range(count)]
            row['slices'].append(dict(descriptor=desc.offset, data=base.offset, length=count, octets=octets))
        if name == 'literal::prefix_crc':
            row['count'] = get(1, 64).literal
            require(row['count'] is not None and row['count'] <= row['slices'][0]['length'], 'unbounded CRC prefix')
        elif name == 'literal::parse':
            row['indirect_result'] = regs[8].offset
        else:
            require(dest == self.cache_entry, 'unexpected literal fixture callee')
            row['cache_records'] = [regs[r].offset for r in (3, 4)]
        require(self.operands.setdefault(pc, row) == row, 'ambiguous fixture operands')
        return super().invoke(dest, regs, get)


def fixtures(image, core):
    available = {'::'.join(fn['name'][k] for k in ('module', 'name')) for fn in core['fns']}
    for fid, (start, raw) in image.core_entries(core).items():
        fn = core['fns'][fid]
        if fn['name']['module'] != 'literal' or not fn['test']:
            continue
        require(fn['ret'] == 'Unit' and not any(fn[k] for k in ('params', 'requires', 'effects')),
                'literal fixture must be a closed Unit function')
        terms = Terms()
        terms.concrete_stack = True
        trace = LiteralInputs(core, image, terms, available, start, raw)
        trace.operands = {}
        paths, excluded = execute(raw, {}, terms, boolean(True), 1, True, start, image, calls=trace)
        require(paths and not excluded, 'incomplete native literal fixture trace')
        yield fid, start, raw, 'literal::' + fn['name']['name'], trace.operands


def pointer(offset):
    return f'(sp-{offset})'


def at_site(row):
    """Specialize the callee's termination and accepted caller domain at the observed stack slots."""
    pc, depth, name = row['pc'], row['frame'], row['callee']
    site = f'@site{pc}'
    slices = row['slices']
    if name == 'literal::prefix_crc':
        n, size = row['count'], slices[0]['length']
        return (f'claim {site} ∧ ∀ a b, claim (Norito.Release.Crc16.prefixReturns '
                f'{size} {n} a b (by decide) (by decide))',
                [f'  exact ⟨{site}, fun a b => Norito.Release.Crc16.prefixReturns {size} {n} a b (by decide) (by decide)⟩'])
    def slot(key, s):
        return pointer(depth - s[key])
    def number(bit):
        return f'(if {bit} then (1 : BitVec 64) else 0)'
    signals = ' '.join(map(number, ('utf1','utf2','tagMatch'))) + ' crc16'
    bits = '(utf1 utf2 tagMatch : Bool) (crc16 : BitVec 16)'
    if name == 'literal::parse':
        tag, candidate = slices
        # The parser reads the suffix and separators from the actual candidate.
        # Bytes populated by the preceding format call are universally quantified.
        data = candidate['octets']
        n, t = candidate['length'], tag['length']
        locs = [t,n-5,*range(n-4,n)]
        require(all(0 <= i < n for i in locs), 'unexpected short literal fixture')
        observed = [data[i] for i in locs]
        digits = [f'b{i}' if x is None else str(x) for i,x in enumerate(observed)]
        unknown = [d for d,x in zip(digits,observed) if x is None]
        pointer_args = [pointer(depth-row['indirect_result']),slot('data',candidate),slot('data',tag),'0',
                        slot('descriptor',candidate),slot('descriptor',tag),'0',str(n),str(t),'0']
        a = ' '.join([*pointer_args,signals,*digits])
        bytes_binder = (' ('+' '.join(unknown)+' : BitVec 8)') if unknown else ''
        return (f'claim {site} ∧ ParseProgress.Done ParseProgress.start ∧ '
                f'({slot("data",candidate)} ≤ (0xffffffffffffffff : BitVec 64)-{n} ∧ '
                f'{slot("data",tag)} ≤ (0xffffffffffffffff : BitVec 64)-{t}) ∧ '
                f'∀ {bits}{bytes_binder}, claim (ParseArguments.literalCase {a})',
                [f'  refine ⟨{site}, ParseProgress.nativeReturns.1, ⟨by bv_omega,by bv_omega⟩, ?_⟩',
                 '  intro utf1 utf2 tagMatch crc16 '+' '.join(unknown), f'  exact ParseArguments.literalCase {a}'])
    out, tag, body = slices
    a = ' '.join(['0',*(slot('data',s) for s in slices),*(slot('descriptor',s) for s in slices),
                  *(str(s['length']) for s in slices),signals])
    return (f'claim {site} ∧ ∀ {bits} (tagCached bodyCached : Bool), FormatProgress.Ready '+
            ' '.join(f'(FormatProgress.R{i}.Done {a})' for i in range(4))+' tagCached bodyCached',
            [f'  refine ⟨{site}, ?_⟩','  intro utf1 utf2 tagMatch crc16 tagCached bodyCached',
             '  apply FormatProgress.helperReturns','  unfold FormatCases0.valid',
             '  cases utf1 <;> cases utf2 <;> cases tagMatch <;> simp <;> bv_omega'])


def run(image, core, out, *, domains, guard, parse, formatter, crc, control, utf8, vector=None, scalar=None):
    out, domains, guard, parse, formatter, crc, control, utf8 = [
        p.resolve() for p in (out, domains, guard, parse, formatter, crc, control, utf8)]
    out.mkdir(parents=True, exist_ok=True)
    digest = sha(image.data)
    certificates = get_report(domains, 'domains.json', digest)
    parser = get_report(parse, 'literal-parse-progress.json', digest)
    crcs = get_report(crc, 'progress.json', digest)
    require(certificates['source_sha256'] == sha((domains/'FixtureDomains.lean').read_bytes()) and
            parser['proof_sha256'] == sha((parse/'ParseProgress.lean').read_bytes()) and
            crcs['obligation_sha256'] == sha((crc/'Crc16Progress.lean').read_bytes()), 'unbound literal callee or loan')
    normal = get_report(guard/'normal', 'normal-guards.json', digest)['entries']
    reloads = get_report(guard/'reload', 'reload.json', digest)['entries']
    imports, probes = linkage(image)
    cfg = ','.join(literal(sorted(values)) for values in
                   (image.starts, imports, [p for p,n in imports.items() if n in ('_exit','___stack_chk_fail')], probes))
    deps = [out, domains, guard/'normal', guard/'reload', guard/'units', parse, parse/'arguments', formatter,
            *(formatter/f'cache{i}' for i in range(4)), crc, control, utf8, vector or utf8/'vector', scalar or utf8/'scalar']
    entries = {}
    for fid, start, machine, name, operands in sorted(
        fixtures(image, core), key=lambda fixture: any(r['callee'].startswith('_') for r in fixture[4].values())
    ):
        uses_format = any(row['callee'].startswith('_') for row in operands.values())
        if uses_format:
            formats = get_report(formatter, 'literal-format-progress.json', digest)
            require(formats['proof_sha256'] == sha((formatter/'FormatProgress.lean').read_bytes()),
                    'unbound literal formatter')
        native_guard, = (g for g in normal if g['name'] == name)
        reload, = (g for g in reloads if g['name'] == name)
        require(native_guard['next_pc'] == reload['next_pc'] and reload['start'] == start,
                'unmatched normal-return check')
        gmodule = native_guard['model']
        old = (guard/'normal'/(gmodule+'.lean')).read_text()
        require(sha(old.encode()) == native_guard['sha256'], 'changed literal guard')
        guard_cert, = native_guard['theorems']
        statement = old.split('theorem '+guard_cert+' ',1)[1].split(' := by',1)[0]
        binders, observed = statement.rsplit(' :\n    observes ',1)
        calls = [(pc, row['target']) for pc,row in operands.items()]
        require(set(calls) == {(site['address'], site['target']) for site in certificates['sites'] if site['caller'] == name}
                and not any(site['caller'] == name for site in certificates['unvisited_internal_calls']),
                'missing literal call domain')
        module = f'LiteralFixture{fid}'
        code = ['import ParseProgress',*(['import FormatProgress'] if uses_format else []),'import FixtureDomains','import '+gmodule,
                'import Lean','namespace '+module,'open Norito.Release.Guards Norito.Release.GuardReload',
                'set_option maxRecDepth 65536','set_option maxHeartbeats 4000000','set_option linter.unusedVariables false',
                f'def start := {start}',f'def code : Array Nat := #{words(machine)}',
                f'def guardBranch := {reload["next_pc"]-4}',f'def guardNext := {reload["next_pc"]}',
                f'def guardFail := {reload["fail"]}',f'def cfg : Norito.Native.Flow.Env := ⟨{cfg}⟩',
                (HERE/'literal_fixture_progress.lean.inc').read_text()]
        depth = next(iter(operands.values()))['frame']
        for pc,row in operands.items():
            expected = crcs['entries']['literal::prefix_crc']['address'] if row['callee'] == 'literal::prefix_crc' else (
                parser['pc'] if row['callee'] == 'literal::parse' else formats['entries'][row['callee']]['pc'])
            require(row['frame'] == depth and row['target'] == expected, 'inconsistent literal fixture call')
            contract, proof = at_site(row)
            code += [f'def At{pc} (sp : BitVec 64) := {contract}',
                     f'theorem child{pc} (sp : BitVec 64) (room : {depth} ≤ sp) : At{pc} sp := by',
                     f'  unfold At{pc}', *proof]
        code += ['def child (sp : BitVec 64) : Nat × Nat → Prop']
        for pc,dest in calls:
            code += [f'  | ({pc},{dest}) => At{pc} sp']
        code += ['  | _ => False','def visits : List (Nat × Nat) := ['+','.join(f'({pc},{dst})' for pc,dst in calls)+']',
                 f'theorem follows : walk code {len(machine)//4} start = some visits := by decide +kernel',
                 f'theorem frozenCall : walk (code.set! {(calls[0][0]-start)//4} 0x14000000) {len(machine)//4} start = none := by decide +kernel',
                 f'theorem nativeReturns {binders} :',
                 f'    walk code {len(machine)//4} start = some visits ∧',
                 '    observes '+observed+f' ∧ claim (@fixture{fid}) ∧ ∀ s ∈ visits, child (BitVec.ofNat 64 top) s := by',
                 f'  refine ⟨follows,{guard_cert} top slide s t fits beforeFP afterFP stable trace,@fixture{fid},?_⟩',
                 f'  have room : ({depth} : BitVec 64) ≤ BitVec.ofNat 64 top := by',
                 '    change _ ≤ top % (2^64)','    rw [Nat.mod_eq_of_lt fits.2]','    exact fits.1',
                 '  intro point member','  simp only [visits,List.mem_cons,List.not_mem_nil,or_false] at member',
                 '  rcases member with '+' | '.join('rfl' for _ in calls)]
        for pc,dest in calls:
            code += [f'  · exact child{pc} _ room']
        code += ['end '+module, 'open Lean in','run_cmd do',
                 '  let base := (← collectAxioms ``ParseProgress.nativeReturns)' +
                 (' ++ (← collectAxioms ``FormatProgress.helperReturns)' if uses_format else ''),
                 f'  for ax in ← collectAxioms ``{module}.nativeReturns do',
                 '    unless (base ++ #[`propext,`Classical.choice,`Quot.sound]).contains ax do throwError "unexpected axiom {ax}"',
                 f'#print axioms {module}.nativeReturns']
        proof = compile_module(out, module, '\n'.join(code)+'\n', deps)
        entries[name] = dict(pc=start, machine_sha256=sha(machine), proof_sha256=proof,
                             theorem=module+'.nativeReturns', calls=list(operands.values()),
                             mutation_pc=calls[0][0], guard_branch=reload['next_pc']-4)
    require(len(entries) == 3, 'incomplete closed literal fixture coverage')
    report = dict(entries=entries, image_sha256=digest, domain='Private aligned stack and callee stacks, stable Darwin guard.')
    write_json(out/'literal-fixture-progress.json',report)
    return report


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    for arg in ('image','core','out','domains','guard','parse','formatter','crc','control','utf8'):
        cli.add_argument(arg,type=Path)
    for arg in ('vector','scalar'):
        cli.add_argument('--'+arg,type=Path)
    a = cli.parse_args()
    source = json.loads(a.core.read_bytes())
    print(list(run(Image(a.image),source,a.out,**{k:v for k,v in vars(a).items() if k not in ('image','core','out')})['entries']))
