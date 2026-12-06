"""Regenerate stateful field and byte caller goals from the ARM64 entries and canonical Core."""
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from core_binding import binding_digest
from macho import Image, require
from release.encoder_span_rows import NAMES, rows, source_call
from span_calls import bind


def proposition(observed, mode, length):
    # Each row is the result of executing the caller with symbolic input/output pointers
    # and old/returned cursors. It includes successful ABI restoration and a unit return.
    require(len(observed) == 24, 'incomplete stateful caller domain')
    return '\n  '.join([
        '∀ (layout : Fin 3) (failed marked ok : Bool),',
        'let native : Array Nat := #' + str(observed),
        'let row := native[((layout.val * 2 + failed.toNat) * 2 + marked.toNat) * 2 + ok.toNat]!',
        'let success := !failed && ok',
        f'let mark := marked || (success && (layout.val == 1) && {length})',
        f'let compact := !failed && ({mode})',
        'row = success.toNat + 2*(!success).toNat + 4*mark.toNat + 8*(!failed).toNat + 16*compact.toNat',
    ])


def generate(imagefile, corefile):
    core = json.loads(corefile.read_bytes())
    ids = bind(core)
    entries = Image(imagefile).core_entries(core)
    advance = core['fns'][ids['encoder','advance']]
    state, = (f for f in core['spec_fns'] if f['name'] == {'module':'encoder','name':'write_state'})
    require(binding_digest(core, [advance,state], source_locations=False) ==
            'bb8d5acfe322da6c3a83a1334fa226d38ba6ba5e6f130e523118a282de6e5893',
            'different signed cursor/failure/length update')
    target = entries[ids['payload','put_span']][0]
    goals = {}
    for name in NAMES:
        length = source_call(core, ids, name)
        wrapper = core['fns'][ids['payload', name]]
        tag, cmp, call, ret = [s['kind'] for s in wrapper['body']]
        variant = tag['Let']['rv']['Variant']['index']
        comparison = cmp['Let']['rv']['Binary']
        require(call['Call']['callee'] == {'Fn':ids['payload','put_span']} and
                comparison['lhs'] == {'Copy':2} and comparison['rhs'] == {'Copy':tag['Let']['dst']} and
                call['Call']['args'][2] == {'Value':{'Copy':cmp['Let']['dst']}} and
                ret['Return']['value'] == {'Copy':call['Call']['dst']}, 'different signed span forwarding')
        relation = {'Eq':'==','Ne':'!='}[comparison['op']]
        require(type(variant) is int and 0 <= variant < 3, 'unexpected signed layout tag')
        entry = entries[ids['encoder',name]]
        observed = rows(name, entry, target)
        goals['encoder::'+name] = dict(kind='Span', address=entry[0],
            proposition=proposition(observed, f'layout.val {relation} {variant}', length))
    return goals


if __name__ == '__main__':
    print(json.dumps(generate(*(Path(arg) for arg in sys.argv[1:]))))
