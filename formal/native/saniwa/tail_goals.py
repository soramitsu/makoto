"""Generate portable proofs of ABI argument setup and tail transfer directly from Core and AArch64."""
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(HERE))
from flow import words
from macho import Image, require


ENTRIES = {'frame::inspect_header', 'literal::checksum', 'payload::read_count', 'payload::read_length'}
USIZE = {'Int': 'Usize'}
BYTES = {'Slice': {'Int': 'U8'}}


def source_argument(core, fn, entries):
    """Interpret each supported Core statement before the terminal call, including argument order."""
    def layout_type(ty):
        if not isinstance(ty, dict) or set(ty) != {'Enum'}:
            return False
        enum = core['types'][ty['Enum']].get('Enum')
        return enum is not None and enum['name'] == {'module':'payload','name':'Layout'} and enum['variants'] == [
            'Fixed', 'Compact', 'Dense']

    vals = {}
    args = fn['params']
    require(len(args) <= 8, 'tail wrapper has stack-passed arguments')
    for i, param in enumerate(args):
        local = param['local']
        ty = fn['locals'][local]['ty']
        kind = param['mode']
        require((kind == 'Ref' and ty == BYTES) or (kind == 'Value' and (ty == USIZE or layout_type(ty))),
                'unsupported tail argument type')
        vals[local] = ('input', i)
    body = [s['kind'] for s in fn['body']]
    for statement in body[:-2]:
        dst, rv = statement['Let']['dst'], statement['Let']['rv']
        require(dst not in vals, 'tail wrapper overwrites a Core input')
        if 'Len' in rv:
            loan = rv['Len']
            require(loan['proj'] == [] and fn['locals'][loan['local']]['ty'] == BYTES, 'expected byte slice length')
            vals[dst] = ('length', vals[loan['local']][1])
        elif 'Variant' in rv:
            variant = rv['Variant']
            enum = core['types'][variant['ty']]['Enum']
            require(enum['name'] == {'module':'payload','name':'Layout'} and enum['variants'] == ['Fixed','Compact','Dense']
                    and 0 <= variant['index'] < 3, 'different layout ABI')
            vals[dst] = ('variant', variant['index'])
        else:
            binary = rv['Binary']
            local = binary['lhs']['Copy']
            tag = vals[binary['rhs']['Copy']]
            require(vals[local][0] == 'input' and tag[0] == 'variant' and binary['op'] in ('Eq','Ne')
                    and fn['locals'][local]['ty'] == fn['locals'][binary['rhs']['Copy']]['ty'], 'unsupported layout test')
            vals[dst] = ('compare', vals[local][1], binary['op'], tag[1])
    call = body[-2]['Call']
    target_id = call['callee']['Fn']
    target = core['fns'][target_id]
    require(len(target['params']) <= 8, 'tail callee has stack-passed arguments')
    require(not call['ghost_args'] and len(call['args']) == len(target['params']) and
            body[-1] == {'Return':{'value':{'Copy':call['dst']}}} and fn['ret'] == target['ret'],
            'tail call must forward the whole result')
    altered = []
    for i, (arg, param) in enumerate(zip(call['args'], target['params'], strict=True)):
        ty = target['locals'][param['local']]['ty']
        if 'Shared' in arg:
            local = arg['Shared']['local']
            require(arg['Shared']['proj'] == [] and param['mode'] == 'Ref' and fn['locals'][local]['ty'] == ty,
                    'different forwarded loan')
            expr = vals[local]
        else:
            val = arg['Value']
            require(param['mode'] == 'Value', 'different tail call mode')
            if 'Const' in val:
                n = val['Const']['Int']
                require(ty == USIZE and n['ty'] == 'Usize', 'unexpected constant type')
                value = int(n['value'])
                require(0 <= value < 2**64, 'invalid Usize literal')
                expr = ('constant', value)
            else:
                local = val['Copy']
                require(fn['locals'][local]['ty'] == ty, 'different forwarded type')
                expr = vals[local]
        if expr != ('input',i):
            altered.append((i,expr))
    require(len(altered) == 1, 'expected one derived tail argument')
    dst, expr = altered[0]
    if expr[0] == 'length':
        value = f'load64 mem (regs {expr[1]} + 8)'
    elif expr[0] == 'constant':
        value = f'({expr[1]} : BitVec 64)'
    else:
        require(expr[0] == 'compare', 'unsupported derived argument')
        op = '=' if expr[2] == 'Eq' else '≠'
        value = f'(if (regs {expr[1]}).setWidth 32 {op} {expr[3]} then 1 else 0)'
    return dst, value, entries[target_id][0]


def proposition(pc, machine, dst, reference, target):
    """Decode the native register, immediate and target independently of the expected Core expression."""
    branch = machine[-1]
    instructions = machine[:-1]
    require(branch >> 26 == 5, 'tail instruction must be B')
    lines = ['∀ (regs : Nat → BitVec 64) (sp : BitVec 64) (mem : BitVec 64 → BitVec 8),']
    first = instructions[0]
    rd, rn = first % 32, (first >> 5) % 32
    if len(instructions) == 1 and first & 0xff800000 == 0x52800000:
        require(rd < 31 and not first & (1 << 22), 'unsupported MOVZ W')
        actual = f'(((BitVec.ofNat 32 {(first>>5)%65536}) <<< {16*((first>>21)%4)}).setWidth 64)'
    elif len(instructions) == 1 and first & 0xffc00000 == 0xf9400000:
        require(rd < 31 and rn < 31, 'unsupported LDR X')
        actual = f'load64 mem (regs {rn} + {8*((first>>10)%4096)})'
    else:
        require(len(instructions) == 2 and first & 0xffc0001f == 0x7100001f and rn < 31,
                'expected CMP W immediate')
        select = instructions[1]
        require(select & 0xffff0fe0 == 0x1a9f07e0 and select%32 < 31, 'expected CSINC Wd, WZR, WZR, cc')
        cc = (select >> 12) % 16
        require(cc in (0,1), 'unsupported CSINC flags')
        rd = select % 32
        zero = f'((regs {rn}).setWidth 32 - {(first>>10)%4096} = 0)'
        # CSINC selects WZR when its encoded condition holds, otherwise WZR+1.
        actual = f'(if {zero} then {cc} else {1-cc})'
    if 'load64' in actual or 'load64' in reference:
        lines.append('let load64 := fun (m : BitVec 64 → BitVec 8) (p : BitVec 64) => ' +
                     ' ++ '.join(f'm (p+{i})' for i in reversed(range(8))))
    lines.extend([f'let pc : Int := {pc+4*len(instructions)}',
                  f'let offset := ((BitVec.ofNat 26 {branch % 2**26}).toInt * 4)',
                  f'let machine := fun (r : Nat) => if r={rd} then ({actual} : BitVec 64) else regs r',
                  f'let expected := fun (r : Nat) => if r={dst} then ({reference} : BitVec 64) else regs r',
                  f'(pc+offset,machine,sp,mem) = (({target} : Int),expected,sp,mem)'])
    return '\n  '.join(lines)


def generate(imagefile, corefile):
    image = Image(imagefile)
    core = json.loads(corefile.read_bytes())
    entries = image.core_entries(core)
    goals = {}
    for idx, (pc, code) in entries.items():
        f = core['fns'][idx]
        name = '::'.join(f['name'][key] for key in ('module','name'))
        if name in ENTRIES:
            claim = proposition(pc, words(code), *source_argument(core, f, entries))
            goals[name] = dict(kind='Tail', address=pc, proposition=claim)
    require(goals.keys() == ENTRIES, 'incomplete portable tail-call family')
    return goals


if __name__ == '__main__':
    print(json.dumps(generate(*(Path(a) for a in sys.argv[1:]))))
