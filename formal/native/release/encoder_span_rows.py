"""Project the two span callers through their linked instructions and signed Core arguments."""
from itertools import product

from collection_calls import Ptr, value_of
from macho import require
from release.encoder_text_rows import source_length
from span_calls import Caller
from utf8 import Routine


NAMES = ('write_field', 'write_bytes')


class Writer(Caller):
    def __init__(self, name, layout, failed, marked, ok):
        super().__init__('encoder', name, layout, 0, 0, 0, ok, 0, failed, marked)
        for reg in (3, 4, 8):
            del self.x[reg]
        self.mode = None
        # The layout has a 32-bit tag, followed by four unconstrained padding bytes.
        self.original[4:8] = [('layout padding', i) for i in range(4)]
        self.init('state', self.original)

    def store(self, p, data):
        require(p.area in ('stack', 'state'), 'store outside private stack or Writer')
        super().store(p, data)

    def branch_link(self, address, target):
        require(self.mode is None and address == target, 'unexpected span call')
        require(self.read(self.x[0], 16) == self.read(Ptr('desc'), 16) and
                self.read(self.x[3], 16) == self.read(Ptr('srcDesc'), 16) and
                self.x[1] == 'pos', 'different span operands')
        self.mode = self.x[2]
        require(self.mode in (0, 1), 'invalid prefix mode')
        self.x = {i: v for i, v in self.x.items() if 19 <= i <= 29 or i == 31}
        self.x.update({0: self.ok, 1: 'final' if self.ok else 0, 30: 'continuation'})
        self.cmp = None
        self.q = {}

    def result(self):
        require(not self.events, 'unexpected direct payload effect')
        final = self.read(Ptr('state'), 40)
        require(final[:16] == self.original[:16] and final[26:] == self.original[26:],
                'changed preserved writer fields or padding')
        pos = value_of(final[16:24])
        require(pos in ('pos', 'final') and final[24] in (0, 1) and final[25] in (0, 1),
                'untyped writer state')
        unit = self.x[0]
        require(isinstance(unit, int) and 0 <= unit < 2**64, 'invalid unit return')
        return (int(pos == 'final') + 2*final[24] + 4*final[25] + 8*int(self.mode is not None) +
                16*int(self.mode == 1) + 32*unit)


def rows(name, entry, target):
    routine = Routine(*entry)
    result = []
    for args in product(range(3), range(2), range(2), range(2)):
        state = Writer(name, *args)
        state.exec(routine, target)
        result.append(state.result())
    require(len(routine.seen) == len(routine.words), 'unvisited instruction in '+name)
    return result


def source_call(core, ids, name):
    fid = ids['encoder', name]
    fields, = ([f['name'] for f in t['Struct']['fields']] for t in core['types']
               if t.get('Struct', {}).get('name') == {'module': 'encoder', 'name': 'Writer'})
    guard, early, cursor, layout, write, result, advance, done = [s['kind'] for s in core['fns'][fid]['body']]

    def field(stmt, key):
        let = stmt['Let']
        require(let['rv'] == {'Load': {'local': 0, 'proj': [{'Field': fields.index(key)}]}},
                'incorrect writer field '+key)
        return {'Copy': let['dst']}

    branch = early['If']
    ret, = branch['then_block']
    require(branch['cond'] == field(guard, 'failed') and not branch['else_block'] and
            ret['kind'] == done == {'Return': {'value': None}}, 'different sticky failure')
    call = write['Call']
    mut = lambda i: {'Mut': {'local': i, 'proj': []}}
    require(call['callee'] == {'Fn': ids['payload', name]} and not call['ghost_args'] and
            call['args'] == [mut(1), {'Value': field(cursor, 'pos')}, {'Value': field(layout, 'layout')},
                             {'Shared': {'local': 2, 'proj': []}}], 'wrong payload call')
    let = result['Let']
    require(let['rv'] == {'Use': {'Copy': call['dst']}}, 'different span result')
    finish = advance['Call']
    require(finish['callee'] == {'Fn': ids['encoder', 'advance']} and finish['dst'] is None and
            not finish['ghost_args'] and finish['args'] == [
                mut(0), {'Value': {'Copy': let['dst']}}, {'Value': {'Const': {'Bool': name == 'write_field'}}}],
            'different writer state update')
    return source_length(core, fid)
