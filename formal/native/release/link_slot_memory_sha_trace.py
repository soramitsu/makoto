"""Propose bounded compressor checkpoints for independent reduction by the Lean kernel."""
from flow import signed
from macho import require


def checkpoints(code, steps, chunk=36):
    """Return the concrete abstract state at each cut. The kernel recomputes every step."""
    regs = [None] * 32
    regs[0], regs[31] = ('state', 0), ('stack', 0)
    counters = {8:None, 12:None}
    flag = None
    pc = 0

    def plus(val, n):
        if val is None:
            return None
        kind, off = val
        return kind, (off+n) % (1<<64) if kind == 'number' else off+n

    def set_reg(d, value):
        regs[d] = value
        if d in counters:
            counters[d] = None

    def snapshot():
        return pc, tuple(regs), counters[8], counters[12], flag

    states = [(0,snapshot())]
    for i in range(steps-1):
        w = code[pc]
        rd, rn, rm = w & 31, (w >> 5) & 31, (w >> 16) & 31
        pos = pc+1
        if w & 0xff00001f == 0x54000001:
            require(flag is not None, 'unresolved checkpoint branch')
            if not flag:
                pos = pc + signed(w >> 5 & 0x7ffff, 19)
        elif w & 0xffc0001f == 0xf100001f:
            value = counters[rn]
            require(value is not None, 'unresolved compare')
            flag = value == (w >> 10 & 4095)
        elif w & 0x3a000000 == 0x28000000:
            mode = w >> 23 & 3
            if mode != 2:
                set_reg(31, plus(regs[31], 8*signed(w >> 15 & 127, 7)))
            elif w >> 22 & 1 and not (w >> 26 & 1):
                set_reg(rd,None)
                set_reg(w >> 10 & 31,None)
        elif w & 0xffc00000 in (0x91000000,0xd1000000):
            k = (w >> 10 & 4095) * (-1 if w >> 30 & 1 else 1)
            old = counters.get(rn)
            set_reg(rd,plus(regs[rn], k))
            if rn == rd and rn in counters and k >= 0 and old is not None:
                counters[rn] = (old+k) % (1<<64)
        elif w & 0xffe0fc00 == 0x8b000000:
            index = regs[rm]
            set_reg(rd,plus(regs[rn],index[1]) if index and index[0]=='number' else None)
        elif w == 0x927df10a:
            index = regs[8]
            set_reg(10,('number',index[1]//8*8) if index and index[0]=='number' else None)
        elif w & 0xffe00000 in (0xd2800000,0x52800000):
            number = w >> 5 & 65535
            set_reg(rd,('number',number))
            if rd in counters:
                counters[rd] = number
        elif w == 0x6f00e400:
            pass
        elif w & 0xbfc00000 == 0xb9000000 or w & 0x3fe0fc00 == 0x38206800:
            pass
        else:
            require(w != 0xd65f03c0, 'checkpoint trace returned too soon')
            set_reg(rd,None)
        pc = pos
        if (i+1)%chunk == 0 or i+2 == steps:
            states.append((i+1,snapshot()))
    require(code[pc] == 0xd65f03c0, 'checkpoint trace missed RET')
    return states


def lean_state(s):
    pc, rs, x8, x12, z = s
    def val(v):
        if v is None:
            return '.unknown'
        return f'.{v[0]} ({v[1]})'
    def optional(v):
        if v is None:
            return 'none'
        return 'some ' + str(v).lower()
    return f'⟨{pc},#[{",".join(map(val,rs))}],⟨{optional(x8)},{optional(x12)},{optional(z)}⟩⟩'


def certificates(code, commit, steps, length):
    # Keep at most one kernel reduction per small interval. The certificate
    # contains no digest-based skips, including repeated SHA rounds.
    states = checkpoints(code,steps)
    cuts = []
    for i, (_, state) in enumerate(states):
        cuts.append(f'def cut{i} : State := {lean_state(state)}')
    lines = []
    lines.append('theorem start : entry = cut0 := by decide +kernel')
    for i, ((at,_), (end,_)) in enumerate(zip(states,states[1:])):
        lines.append(f'theorem hop{i} : segment program {length} {end-at} cut{i} = some cut{i+1} := by decide +kernel')
    last = len(states)-1
    lines.append(f'theorem good{last} : check program {length} 1 cut{last} = true := by decide +kernel')
    # Identify an actual step of the changed machine, with the same pre-store
    # state reached by the original. Both programs are checked over the prefix.
    pc_when = next(i for i, (_, st) in enumerate(states) if st[0] >= commit)
    before = max(0,pc_when-1)
    for i in range(before):
        n = states[i+1][0]-states[i][0]
        lines.append(f'theorem changedHop{i} : segment changed {length} {n} cut{i} = some cut{i+1} := by decide +kernel')
    lines.append(f'theorem bad{before} : check changed {length} {steps-states[before][0]} cut{before} = false := by decide +kernel')
    # Each local equality above was reduced in the kernel. Link those equalities
    # by their precise fuel and endpoints so elaboration never unfolds the
    # entire compressor when inferring an implicit checkpoint.
    joins = []
    joins.append('attribute [local irreducible] check segment')
    for stop, prog, name, truth, join, hop in (
            (last,'program','good','true','segmentThen','hop'),
            (before,'changed','bad','false','segmentThenReject','changedHop')):
        for i in reversed(range(stop)):
            at, end = states[i][0], states[i+1][0]
            joins.append(f'theorem {name}{i} : check {prog} {length} {steps-at} cut{i} = {truth} := '
                         f'@{join} {prog} {length} {end-at} {steps-end} cut{i} cut{i+1} {hop}{i} {name}{i+1}')
    return cuts, lines, joins
