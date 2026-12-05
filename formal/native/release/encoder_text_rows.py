"""Project the linked stateful writer's register and memory effects for each ABI discriminant."""
from itertools import product
import struct

from encoder_calls import trace
from macho import require
from utf8 import Routine


def state_table(entry, target):
    routine = Routine(*entry)
    rows = [trace(routine, 'write_text', target, layout, failed, marked, ok, 0)
            for layout, failed, marked, ok in product(range(3), range(2), range(2), range(2))]
    require(len(routine.seen) == len(routine.words), 'uninterpreted encoder::write_text instruction')
    return rows


def source_length(core, fid):
    """Read the actual write_state invocation, including the old arguments and final length flag."""
    clause, = core['fns'][fid]['ensures']
    callee, args = clause['prop']['kind']['Call']
    require(core['spec_fns'][callee]['name'] == {'module': 'encoder', 'name': 'write_state'},
            'unexpected writer state specification')
    def operand(node):
        op, value = next(iter(node['kind'].items()))
        if op in ('Old', 'View'):
            return (op, operand(value))
        require(op in ('Local', 'Bool'), 'unexpected writer operand')
        return (op, value)
    terms = list(map(operand, args))
    require(terms[:4] == [('Old', ('Local', 0)), ('Local', 0), ('View', ('Old', ('Local', 1))),
                           ('View', ('Local', 1))] and len(terms) == 5 and terms[-1][0] == 'Bool',
            'different writer state contract operands')
    return str(terms[-1][1]).lower()


def mutations(entry, target):
    start, code = entry
    changes = []
    for off in range(0, len(code), 4):
        word, = struct.unpack_from('<I', code, off)
        if word >> 26 == 0b100101:
            mask, label = 1, 'callee'
        elif word & 0xffc00000 in (0x39000000, 0xf9000000):
            mask, label = 1 << 10, 'writer field store'
        elif word == 0x3d8003e0:
            mask, label = 1, 'callee output descriptor'
        elif word & 0xff000000 in (0x34000000, 0x35000000):
            mask, label = 1 << 24, 'state branch'
        else:
            continue
        changed = bytearray(code)
        struct.pack_into('<I', changed, off, word ^ mask)
        try:
            state_table((start, changed), target)
        except (ValueError, KeyError) as error:
            changes.append(dict(pc=start+off, old=word, new=word^mask, property=label, reason=str(error)))
        else:
            raise ValueError(f'accepted a changed encoder::write_text {label} at {off:#x}')
    require({change['property'] for change in changes} ==
            {'callee', 'writer field store', 'callee output descriptor', 'state branch'}, 'missing writer mutation')
    return changes


def compile_checks(directory, core, entries, ids, paths):
    from copy import deepcopy
    from pathlib import Path
    from release.acyclic_progress import compile_module
    from norito import sha

    fid = ids['encoder', 'write_text']
    entry = entries[fid]
    target = entries[ids['text', 'write']][0]
    rows = state_table(entry, target)
    length = source_length(core, fid)
    source = (Path(__file__).with_name('encoder_text_result.lean.inc')).read_text()
    source = source.replace('MACHINE_ROWS', str(rows)).replace('SOURCE_LENGTH', length)
    proof = compile_module(directory, 'EncoderText', source, paths)
    changed = dict(core, fns=list(core['fns']))
    changed['fns'][fid] = deepcopy(core['fns'][fid])
    length_arg = changed['fns'][fid]['ensures'][0]['prop']['kind']['Call'][1][-1]['kind']
    length_arg['Bool'] = not length_arg['Bool']
    changed_length = source_length(changed, fid)
    negative = f"""import EncoderText
namespace EncoderTextControl
open MakotoPkg.m_encoder MakotoPkg.m_payload
def initial : T_Writer := ⟨.v_Compact,1,0,false,false,0⟩
def finalState : T_Writer := {{initial with f_pos := 1, f_compact_length := true}}
theorem lengthFlag : Norito.Release.EncoderText.signed initial finalState [0] [0] ∧
    ¬sf_write_state initial finalState [0] [0] {changed_length} := by
  simp [Norito.Release.EncoderText.signed,sf_write_state,sf_wrote,initial,finalState,Makoto.Seq.len]
end EncoderTextControl
"""
    source_control = compile_module(directory, 'EncoderTextControl', negative, paths)
    return dict(entry='encoder::write_text', start=entry[0], callee=target, machine_sha256=sha(entry[1]),
                machine_words=len(entry[1])//4, discriminant_cases=len(rows), proof_sha256=proof,
                source_mutation_sha256=source_control, mutation_controls=mutations(entry,target),
                theorem='Norito.Release.EncoderText.verified')
