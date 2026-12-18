#!/usr/bin/env python3
"""Replay the linked wide division helpers on Darwin arm64 with Lean 4.30.0.

Compile the benchmark's unsigned pair and its signed counterpart into separate
Mach-O images. Exhaustively follow direct branches in each wrapper and callee.
Lift the actual register operands to Lean and check the resulting conditions
and returned words against the equations in WideDivisionArm.lean.

Trusted in addition to Lean: this restricted decoder, symbolic execution and
the Mach-O reader. Assume the Darwin ABI, distinct valid objects for the pair
and 64-byte frame, and ordinary execution without asynchronous faults. No
claim about caller guards, timing, or differently compiled/inlined helpers.
"""
import argparse
import copy
from dataclasses import dataclass
import json
import os
from hashlib import sha256
from pathlib import Path
import runpy
import re
import shutil
import struct
import subprocess
from tempfile import TemporaryDirectory

from macho import Image, require


ROOT = Path(__file__).resolve().parents[2]
BENCH = ROOT / 'crates/makoto-cgen/benchmarks/wide_division.py'
MODEL = ROOT / 'formal/lean/audit/WideDivision.lean'
TEXT = {
    'current': (38, 164, '5ed929b4c25cbbfa1dadbaf75c22b260481908059bea9594d31118b6d5f8add0'),
    'signed_pair': (38, 180, 'a5f338ef877f21da9d75e3353ad12a820668b3d28aa91f1f7ccc59deb8717790'),
}
PAIR_HASH = '1079932e359429326ed12ac4a87f9b0c59f4c207c67b7ed3154d22dbfe745497'
ARG = ['(lo n)', '(hi n)', '(lo d)', '(hi d)']
SAVED = {r: ('saved', r) for r in range(18, 31)}


def linked(work, sign):
    bench = runpy.run_path(str(BENCH))
    pair = bench['helper_source']('current', (ROOT / bench['SOURCE']).read_text())
    require(sha256(pair.encode()).hexdigest() == PAIR_HASH, 'changed helper C')
    name = 'signed_pair' if sign else 'current'
    if sign:
        require(pair.count('pair current(') == 1
                and pair.count('mk_w_div(a, b, 0), mk_w_rem(a, b, 0)') == 1, 'pair wrapper')
        pair = pair.replace('pair current(', 'pair signed_pair(')
        pair = pair.replace('mk_w_div(a, b, 0), mk_w_rem(a, b, 0)',
                            'mk_w_div(a, b, 1), mk_w_rem(a, b, 1)')
    (work / f'{name}.c').write_text(pair)
    subprocess.run(['clang', *bench['FLAGS'], '-c', f'{name}.c'], cwd=work, check=True)
    subprocess.run(['clang', '-dynamiclib', '-Wl,-no_fixup_chains', f'{name}.o',
                    '-o', f'{name}.dylib'], cwd=work, check=True)
    image = Image(work / f'{name}.dylib')
    start, pair = image.symbol('_' + name)
    target, leaf = image.symbol('_mk_w_quotient')
    require(start == image.export_address('_' + name), 'pair export differs')
    require(image.starts == [start, target] and not image.patches, 'unexpected image layout')
    require(start + len(pair) == target and len(leaf) % 4 == 0, 'unaligned helper')
    require((len(pair)//4, len(leaf)//4, sha256(pair + leaf).hexdigest()) == TEXT[name],
            f'changed linked instructions for {name}')
    return (struct.unpack(f'<{len(pair)//4}I', pair), struct.unpack(f'<{len(leaf)//4}I', leaf))


class State:
    def __init__(self):
        self.reg = dict(SAVED)
        self.reg.update(enumerate(ARG))
        self.reg[8] = ('out',)
        self.reg[31] = '0'
        self.sp = 0
        self.stack = {}
        self.out = {}
        self.call = False
        self.cond = {}
        self.lines = []
        self.tests = []
        self.path = ()
        self.pc = 0

    def term(self, op, *args):
        require(all(isinstance(x, str) for x in args), f'non-scalar input to {op}')
        name = f'v{len(self.lines)}'
        self.lines.append(f"  let {name} := {op} {' '.join(args)}")
        return name

    def flags(self, **conditions):
        self.cond = {int(k[1:]): v for k, v in conditions.items()}

    def pair(self, code, rd, rn, ra, off):
        # Only the known pre-index allocation and post-index release.
        if code == 0xa9800000:
            require(rn == 31 and self.sp == 0 and off == -64, 'bad frame entry')
            self.stack.clear()
            self.sp = -64
            off = 0
        load = code in (0xa9400000, 0xa8c00000)
        if code == 0xa8c00000:
            require(rn == 31 and self.sp == -64 and off == 64, 'bad frame exit')
            off = 0
        if rn == 31:
            require(self.sp == -64 and 0 <= off <= 48, 'stack pair outside frame')
            if load:
                require(rd != ra and 31 not in (rd, ra), 'bad restore registers')
                self.reg[rd], self.reg[ra] = self.stack[off], self.stack[off+8]
            else:
                self.stack[off], self.stack[off+8] = self.reg[rd], self.reg[ra]
        else:
            require(not load and self.reg[rn] == ('out',) and off in (0, 16)
                    and off not in self.out, 'bad result store')
            self.out[off] = self.term('join', self.reg[rd], self.reg[ra])
        if code == 0xa8c00000:
            self.sp = 0

    def step(self, w):
        # Every accepted class masks out only operand fields decoded here.
        r, t = self.reg, self.term
        rd, rn, ra, rm = (w >> i & 31 for i in (0, 5, 10, 16))
        op, op2 = w & 0xffe0fc00, w & 0xfffffc00
        if w & 0xffc00000 in (0xa9000000, 0xa9400000, 0xa9800000, 0xa8c00000):
            off = ((w >> 15 & 127) ^ 64) - 64
            self.pair(w & 0xffc00000, rd, rn, ra, 8 * off)
            return
        if w == 0x9100c3fd:
            require(self.sp == -64, 'frame pointer without allocation')
            r[29] = ('fp',)
            return
        if w & 0xffe00000 in (0x12800000, 0x52800000, 0xd2800000):
            imm = w >> 5 & 65535
            value = str(0xffffffff - imm if w >> 23 == 0x25 else imm)
        elif op == 0xaa000000 and rn == 31:
            value = r[rm]  # MOV
        elif w & 0xffffffe0 == 0x1a9f37e0:
            value = t('bit', self.cond[2])  # CSET HS
        elif op in (0x9a800000, 0x9a801000, 0x1a800000, 0x1a801000):
            value = t('pick' if w >> 31 else 'pick32', self.cond[w >> 12 & 15], r[rn], r[rm])
        elif op2 == 0xf1000000 and rd == 31 and rn != 31:
            self.flags(c0=t('zero', r[rn]), c1=t('nonzero', r[rn]))
            return
        elif op2 == 0xf27a0000 and rd == 31:
            self.flags(c1=t('test64', r[rn]))
            return
        elif op == 0x6b000000 and rd == 31:
            self.flags(c0=t('eq32', r[rn], r[rm]))
            return
        elif op in (0xeb000000, 0xfa000000):
            a, b = r[rn], r[rm]
            if op == 0xeb000000:
                value, carry = t('sub', a, b), t('ge', a, b)
            else:
                value, carry = t('sbc', a, b, self.cond[2]), t('sge', a, b, self.cond[2])
            self.flags(c2=carry)
        elif op == 0xab000000:
            value = t('add', r[rn], r[rm])
            self.flags(c2=t('carry', r[rn], r[rm]))
        elif op in (0x9a000000, 0xda000000):
            value = t('adc' if op == 0x9a000000 else 'sbc', r[rn], r[rm], self.cond[2])
        elif w & 0xffe08000 in (0x9b000000, 0x9b008000, 0x1b008000):
            kind = {0x9b000000: 'madd', 0x9b008000: 'msub', 0x1b008000: 'msub32'}
            value = t(kind[w & 0xffe08000], r[rn], r[rm], r[ra])
        elif op in BINARY:
            value = t(BINARY[op], r[rn], r[rm])
        elif op == 0x2a200000 and rn == 31:
            value = t('inv32', r[rm])
        elif op2 == 0xb3607c00:
            value = t('insert32', r[rd], r[rn])
        elif op2 in UNARY:
            value = t(UNARY[op2], r[rn])
        elif w & 0xffc0fc00 == 0xd340fc00:
            value = t('shr', r[rn], str(w >> 16 & 63))
        else:
            raise ValueError(f'unknown instruction {self.pc}: {w:08x}')
        if rd != 31:
            r[rd] = value


BINARY = {
    0x0b000000: 'add32', 0x4b000000: 'sub32', 0x8b000000: 'add', 0xcb000000: 'sub',
    0x8a000000: 'band', 0xca000000: 'bxor', 0xaa000000: 'bor', 0x9ac00800: 'quot',
    0x9bc07c00: 'mulhi', 0x9ac02000: 'shl', 0x9ac02400: 'shr',
    0x93c00400: 'extr1', 0x93c08000: 'extr32', 0x8b80fc00: 'addMask',
    0xaa008000: 'orLeft', 0xaa408000: 'orRight',
}
UNARY = {
    0x51008000: 'subImm', 0x52000000: 'flip', 0x927b0000: 'and32',
    0x937ffc00: 'mask', 0xd37ff800: 'twice',
}


def paths(words, wrapper, signed=False):
    """Enumerate both continuations without assuming any input relation."""
    entry = State()
    if not wrapper:
        del entry.reg[8]
    if signed:
        # The magnitude block established these four outputs. Retain the
        # original signs as opaque tags. They must survive to the join.
        entry.reg = {**SAVED, 31: '0', 1: ('n',), 3: ('d',)}
        entry.reg.update(zip((9, 11, 8, 10), ARG))
    pending = [entry]
    complete = {}
    reached = set()
    while pending:
        s = pending.pop()
        while True:
            pc = s.pc
            if signed and pc == len(words):
                require(s.reg[1] == ('n',) and s.reg[3] == ('d',)
                        and s.sp == 0 and all(s.reg[i] == x for i, x in SAVED.items())
                        and not s.out and s.path not in complete, 'invalid sign join')
                s.reg[0], s.reg[1] = s.reg[8], s.reg[12]
                complete[s.path] = s
                break
            require(0 <= pc < len(words), 'escaped code')
            reached.add(pc)
            w = words[pc]
            if w == 0xd65f03c0:  # RET X30
                require(not signed and s.sp == 0
                        and all(s.reg[i] == x for i, x in SAVED.items()), 'ABI changed')
                require(s.path not in complete and set(s.out) == ({0, 16} if wrapper else set()), 'invalid return')
                complete[s.path] = s
                break
            if w >> 26 == 0x25:  # BL
                require(wrapper and pc + (w & 0x03ffffff) == len(words)
                        and s.sp == -64 and not s.call and [s.reg[i] for i in range(4)] == ARG,
                        'unexpected callee or operands')
                s.call = True
                # The leaf must independently return its result in x0:x1.
                s.reg = {k: v for k, v in s.reg.items() if 18 <= k <= 29 or k == 31}
                s.reg.update({0: 'q.1', 1: 'q.2', 30: ('lr',)})
                s.cond = {}
            elif w >> 26 == 5:  # B
                s.pc += w & 0x03ffffff
                require(s.pc > pc, 'non-forward B')
                continue
            elif w >> 24 in (0xb4, 0xb5) or w & 0xff00001f == 0x54000002:
                # CBZ/CBNZ Xd, B.HS. All offsets in instructions.
                off = w >> 5 & 0x7ffff
                require(0 < off < 0x40000, 'non-forward branch')
                if w >> 24 == 0x54:
                    test = s.cond[2]
                else:
                    test = s.term('zero' if w >> 24 == 0xb4 else 'nonzero', s.reg[w & 31])
                s.tests.append(test)
                taken = copy.deepcopy(s)
                taken.path += (True,)
                taken.pc += off
                pending.append(taken)
                s.path += (False,)
            else:
                s.step(w)
            s.pc += 1
    require(reached == set(range(len(words))), 'instructions outside branch coverage')
    return complete


PAIR_PATHS = {(True,): 'zeroPath', (False, False): 'wordPath', (False, True): 'callPath'}
LEAF_PATHS = {(False,): 'unitPath', (True, False): 'smallPathArm',
              (True, True, True): 'largePath', (True, True, False, True): 'shortPath',
              (True, True, False, False): 'longPath'}


@dataclass(frozen=True)
class Equation:
    args: str
    spec: str
    body: str

    def emit(self, name="example"):
        return f'{name} {self.args} : {self.spec} = {self.body} := rfl\n'


def example(s, args, spec, value):
    # Keep the data dependencies, including every tested flag.
    lines = [value]
    needed = set(re.findall(r'v\d+', value))
    for line in reversed(s.lines):
        if line.split()[1] in needed:
            lines.append(line)
            needed.update(re.findall(r'v\d+', line))
    body = '\n'.join(reversed(lines[1:])) + '\n  ' + lines[0]
    if args.startswith('(n d : Pair)') or args.startswith('(n d q : Pair)'):
        for old, new in zip(ARG, ['n.1', 'n.2', 'd.1', 'd.2']):
            body = body.replace(old, new)
    return Equation(args, spec, f'(\n{body})')


def sign_blocks(words):
    # The logical cut points keep kernel reductions local. The input/output
    # register maps are shared with paths(), which checks all five joins.
    s = State()
    del s.reg[8]
    for w in words[:10]:
        s.step(w)
    require(s.reg[1] == ARG[1] and s.reg[3] == ARG[3] and not s.out and s.sp == 0
            and all(s.reg[i] == x for i, x in SAVED.items()), 'invalid magnitude frame')
    a, b, c, d = (s.reg[i] for i in (9, 11, 8, 10))
    yield example(s, '(n d : Pair)', '(absArm n,absArm d)', f'(({a}, {b}), ({c}, {d}))')
    s = State()
    s.reg = {**SAVED, 31: '0', 1: ARG[1], 3: ARG[3], 8: 'q.1', 12: 'q.2'}
    for w in words[-8:-1]:
        s.step(w)
    require(words[-1] == 0xd65f03c0 and not s.out and s.sp == 0
            and all(s.reg[i] == x for i, x in SAVED.items()), 'invalid signed return')
    yield example(s, '(n d q : Pair)', 'signArm n d q', f'({s.reg[0]}, {s.reg[1]})')


def examples(images, sign):
    pair, leaf = images
    result = []
    traces = paths(pair, True)
    require(PAIR_PATHS.keys() == traces.keys(), 'unexpected wrapper control flow')
    for branch, name in PAIR_PATHS.items():
        s = traces[branch]
        require(s.call == (name == 'callPath'), 'unexpected call path')
        spec = f'{name} n d' + (' q' if s.call else '')
        args = '(n d : Nat)' + (' (q : Pair)' if s.call else '')
        value = f"([{', '.join(s.tests)}], ({s.out[0]}, {s.out[16]}))"
        result.append(example(s, args, spec, value))
    if sign:
        result.extend(sign_blocks(leaf))
        leaf = leaf[10:-8]
    traces = paths(leaf, False, sign)
    require(LEAF_PATHS.keys() == traces.keys(), 'unexpected quotient control flow')
    for branch, name in LEAF_PATHS.items():
        s = traces[branch]
        value = f"([{', '.join(s.tests)}], ({s.reg[0]}, {s.reg[1]}))"
        result.append(example(s, '(n d : Pair)', f'{name} n d', value))
    return result


HEADER = """import audit.WideDivisionArm
open Makoto.WideDivision.Arm
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
"""


def dispatch(name, traces, sign):
    """Use the actual lifted bodies and the branch directions of their paths."""
    def rows(patterns, equations):
        rows = []
        for pattern, eq in zip(patterns, equations, strict=True):
            directions = ', '.join('true' if t else 'false' for t in pattern)
            rows.append(f'([{directions}], {eq.body})')
        return '[\n  ' + ',\n  '.join(rows).replace('\n  let', '\n    let') + ']'

    wrappers = rows(PAIR_PATHS, traces[:3])
    leaves = rows(LEAF_PATHS, traces[-5:])
    code = f"""
namespace {name}
def wrapper (n d : Nat) (q : Pair) : List (List Bool × Trace) := {wrappers}
def leaf (n d : Pair) : List (List Bool × Trace) := {leaves}
theorem wrapper_table (n d : Nat) (q : Pair) : wrapper n d q = pairs n d q := rfl
theorem leaf_table (n d : Pair) : leaf n d = leaves n d := rfl
#print axioms wrapper_table
#print axioms leaf_table
"""
    if sign:
        code += f"""
def magnitudes (n d : Pair) : Pair × Pair := {traces[3].body}
def finish (n d q : Pair) : Pair := {traces[4].body}
theorem result (a b : BitVec 128) :
    let n := splitW a.toNat
    let d := splitW b.toNat
    let m := magnitudes n d
    ((select (leaf m.1 m.2)).flatMap (fun q =>
      select (wrapper a.toNat b.toNat (finish n d q)))).map asWords =
      [if b = 0 then (0,0) else (a.sdiv b,a.srem b)] := by
  exact linked_signed a b
"""
    else:
        code += """
theorem result {n d : Nat} (hn : n < 2^128) (hd : d < 2^128) :
    (select (leaf (splitW n) (splitW d))).flatMap (fun q => select (wrapper n d q)) =
      [if d = 0 then (0,0) else (n/d,n%d)] := by
  exact linked_unsigned hn hd
"""
    return code + f'#print axioms result\nend {name}\n\n'



def controls(images, sign, compile_bad):
    """Bypass the pin to test the decoder and the generated Lean comparisons."""
    pair, leaf = images
    rejected = []
    for label, pc, word, reason in [
        ('return register', 8, pair[8] ^ 32, 'unknown instruction'),
        ('call target', 23, pair[23] ^ 1, 'unexpected callee'),
        ('branch target', 1, pair[1] & ~(0x7ffff << 5), 'non-forward branch'),
        ('stack depth', 13, pair[13] ^ (1 << 15), 'bad frame entry'),
        ('output offset', 7, pair[7] ^ (2 << 15), 'bad result store'),
    ]:
        try:
            examples((pair[:pc] + (word,) + pair[pc+1:], leaf), sign)
        except ValueError as e:
            require(reason in str(e), f'{label}: {e}')
            rejected.append(label)
            continue
        raise ValueError('accepted ' + label)
    # Change UDIV's numerator register on the word path. All opcodes, branch
    # destinations and register reads must remain supported.
    changed = pair[:4] + (pair[4] ^ 32,) + pair[5:]
    compile_bad(examples((changed, leaf), sign)[1].emit())
    rejected.append('word quotient')
    # Change the sign input in the signed suffix or the high comparison
    # operand on the unsigned unit path.
    index = len(leaf) - 8 if sign else 3
    bad = leaf[:index] + (leaf[index] ^ ((2 << 5) if sign else (2 << 16)),) + leaf[index+1:]
    compile_bad(examples((pair, bad), sign)[4 if sign else 3].emit())
    rejected.append('sign' if sign else 'quotient comparison')
    # A different direction vector can preserve each individual equation.
    # Check that the entire table, including the decisions, is bound.
    table = dispatch('changed', examples(images, sign), sign)
    prefix = table.split('def leaf ', 1)[0]
    require('([true],' in prefix, 'missing branch')
    compile_bad(prefix.replace('([true],', '([false],', 1) +
                'example (n d : Nat) (q : Pair) : wrapper n d q = pairs n d q := rfl\nend changed\n')
    rejected.append('reversed decision')
    return rejected


def audit(work, tools, mutations):
    tools = tools.resolve()
    env = dict(os.environ, LEAN_PATH=str(work), PATH=str(tools) + os.pathsep + os.environ['PATH'])
    flags = ['-j2', '-s65536', '-DautoImplicit=false', '-DwarningAsError=true']

    def run(*cmd, reject=False):
        result = subprocess.run([tools / cmd[0], *cmd[1:]], cwd=work, env=env,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        if reject:
            require(result.returncode == 1 and 'rfl' in result.stdout
                    and 'error: Type mismatch' in result.stdout,
                    'expected a failed equation, got ' + result.stdout)
        else:
            require(result.returncode == 0, result.stdout)
        return result.stdout

    def compile_bad(equation):
        (work / 'Bad.lean').write_text(HEADER + equation)
        run('lean', *flags, 'Bad.lean', reject=True)

    def check(module, count):
        path = module.replace('.', '/')
        log = run('lean', *flags, '-o', path + '.olean', path + '.lean')
        lines = log.replace(',\n ', ', ').splitlines()
        require(len(lines) == count, f'unexpected reports for {module}: {log}')
        for line in lines:
            require(re.fullmatch(r"'[\w.]+?'\s+(does not depend on any axioms|"
                                 r"depends on axioms: \[propext(, (Classical.choice, )?Quot.sound)?\])",
                                 line), 'unexpected dependencies: ' + line)
        run('leanchecker', module)
        return {'dependencies_checked': count,
                'source_sha256': sha256((work / (path + '.lean')).read_bytes()).hexdigest()}

    version = run('lean', '--version').strip()
    require('version 4.30.0,' in version, 'use Lean 4.30.0')
    report = {'lean': version, 'modules': {}, 'images': {}}
    (work / 'audit').mkdir()
    source = HEADER
    images = {}
    for sign, name in enumerate(TEXT):
        images[name] = linked(work, sign)
        traces = examples(images[name], sign)
        require(len(traces) == 8 + 2 * sign, 'incomplete traces')
        for i, trace in enumerate(traces):
            lemma = f'{name}_trace{i}'
            source += trace.emit('theorem ' + lemma)
            source += f'#print axioms {lemma}\n\n'
        source += dispatch(name, traces, sign)
        pair, leaf, digest = TEXT[name]
        report['images'][name] = {'pair_words': pair, 'leaf_words': leaf, 'text_sha256': digest,
                                  'wrapper_paths': 3, 'quotient_paths': 5, 'sign_blocks': 2 * sign}
    (work / 'Checks.lean').write_text(source)
    for name, count in [('WideDivision', 21), ('WideDivisionArm', 10)]:
        shutil.copyfile(MODEL.with_name(name + '.lean'), work / 'audit' / (name + '.lean'))
        report['modules'][name] = check('audit.' + name, count)
    report['modules']['Checks'] = check('Checks', 24)
    if mutations:
        for sign, name in enumerate(TEXT):
            report['images'][name]['rejected'] = controls(images[name], sign, compile_bad)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean-bin', type=Path, required=True, help='trusted Lean 4.30.0 bin')
    parser.add_argument('--mutations', action='store_true')
    args = parser.parse_args()
    with TemporaryDirectory(prefix='wide-division-arm-') as tmp:
        print(json.dumps(audit(Path(tmp), args.lean_bin, args.mutations), indent=2))


if __name__ == '__main__':
    main()
