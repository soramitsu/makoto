"""Reconstruct get_prefix control flow and certify the fixed-width bounds pruning."""
from itertools import product
import struct
from crc16 import signed
from macho import require


def successors(pc, word):
    if word == 0xd65f03c0:  # RET X30.
        return []
    if word >> 26 == 5:
        return [pc + 4*signed(word & 0x3ffffff, 26)]
    if word & 0xff000010 == 0x54000000 or word & 0x7e000000 == 0x34000000:
        return [pc+4, pc + 4*signed(word >> 5 & 0x7ffff, 19)]
    if word & 0x7e000000 == 0x36000000:
        return [pc+4, pc + 4*signed(word >> 5 & 0x3fff, 14)]
    require(word >> 26 != 0x25 and word >> 24 not in (0xd4,0xd6),
            'unexpected call, exception or indirect branch in get_prefix')
    return [pc+4]


def generate(body, lifted, template):
    words = struct.unpack('<'+'I'*(len(body)//4),body)
    graph = [successors(i*4, word) for i,word in enumerate(words)]
    require(all(0<=q<len(body) for edges in graph for q in edges), 'prefix branch escapes entry')
    # The earlier control words enforce end <= len, pos <= end, 8 <= end - pos.
    require(words[0x6c//4:0x74//4] == (0xeb0a005f,0x540000a9) and
            words[0x90//4:0xa0//4] == (0xeb01004e,0x54000683,0xf10021df,0x54000643),
            'changed fixed decoder entry guards')
    tested = (0xa8,0xb8,0xd0,0xe4)
    guards = []
    for pc in tested:
        calc, cmp_, branch = words[pc//4-2:pc//4+1]
        reg = calc & 31
        require(calc & 0xffc003e0 == 0x91000020 and reg!=31 and
                cmp_ == (0xeb0a001f | reg<<5), 'expected ADD Xd,X1,#j and CMP Xd,X10')
        j = calc>>10 & 4095
        require(j<8 and branch & 0xff00001e == 0x54000002, 'expected B.HS/B.LO and an in-range byte')
        fall, target = graph[pc//4]
        lo, hs = (target,fall) if branch&1 else (fall,target)
        guards.append(dict(pc=pc,offset=j,when_below=lo,when_above_or_equal=hs))
    forced = {g['pc']:g['when_below'] for g in guards}
    entry_guards = ((0x70,graph[0x70//4][1],graph[0x70//4][0]),
                    (0x94,graph[0x94//4][0],graph[0x94//4][1]),
                    (0x9c,graph[0x9c//4][0],graph[0x9c//4][1]))
    live = set()
    admitted_sets = []
    for conditions in product((False,True),repeat=3):
        selected = forced.copy()
        for (pc,yes,no),value in zip(entry_guards,conditions,strict=True):
            selected[pc] = yes if value else no
        reached, work = set(), [0]
        while work:
            pc = work.pop()
            if pc in reached:
                continue
            reached.add(pc)
            work.extend([selected[pc]] if pc in selected else graph[pc//4])
        require(all(conditions) or not reached.intersection(forced), 'fixed index guards reached before bounds')
        key = ', '.join(str(v).lower() for v in conditions)
        admitted_sets.append(f'  | {key} => {sorted(reached)}')
        live.update(reached)
    require(live == lifted, 'lifted prefix words differ from the bound-pruned control flow')
    excluded = sorted(set(range(0,len(body),4))-live)
    branch = []
    pruned = []
    for g in guards:
        pc,j,lo,hs = g['pc'],g['offset'],g['when_below'],g['when_above_or_equal']
        branch.append(f'  | {pc} => if pos + {j} < len then [{lo}] else [{hs}]')
        pruned.append(f'  | {pc} => [{lo}]')
    entries = [f'  | {pc} => if {b} then [{yes}] else [{no}]'
               for b,(pc,yes,no) in zip(('endFits','posFits','widthFits'),entry_guards,strict=True)]
    source = (template.replace('ENTRY_GUARDS','\n'.join(entries)).replace('ADMITTED_SETS','\n'.join(admitted_sets))
              .replace('INDEX_GUARDS',str(list(tested))).replace('RAW_GRAPH',str(graph)).replace('LIVE_PCS',str(sorted(live)))
              .replace('DATA_EDGES','\n'.join(branch)).replace('PRUNED_EDGES','\n'.join(pruned)))
    return source,dict(reachable_words=len(live),unreachable_word_offsets=excluded,fixed_guard_edges=guards,
                       theorem='Norito.Release.PrefixFlow.coverage')


def controls(body, lifted, template):
    mutations = [
        (0x98, 0xf10011df, 'lowered fixed-width admission to four bytes'),
        (0xa4, 0xeb0b017f, 'compared fixed byte index with itself'),
        (0x68, 0x14000000 | ((0x1a0-0x68)//4), 'redirected a compact exit into an excluded block'),
    ]
    for pc, replacement, name in mutations:
        candidate = bytearray(body)
        struct.pack_into('<I',candidate,pc,replacement)
        try:
            generate(candidate,lifted,template)
        except ValueError:
            continue
        raise ValueError('prefix flow control accepted: '+name)
    return [name for _,_,name in mutations]
