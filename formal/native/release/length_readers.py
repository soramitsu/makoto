"""Check the linked public length and count readers against their signed Option contracts."""
import argparse
import json
from pathlib import Path
import struct
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from crc16 import signed
from flow import PIN
from macho import Image, require
from norito import sha, write_json
from release.acyclic_progress import compile_module
from release.module_identity import objects, stale_archive_control, check_archive
from release.string_results import archived
from release.string_signed import clauses
from span_calls import bind

READERS = (('read_length', 'lengthMode'), ('read_count', 'countMode'))


def wrapper(entry, target, symbol):
    start, code = entry
    require(len(code)==12, 'prefix wrapper must contain exactly three instructions')
    compare, select, tail = struct.unpack('<III',code)
    require(compare & 0xffc003ff == 0x7100007f, 'expected CMP W3, #layout')
    require(select & 0xffff0fff == 0x1a9f07e3, 'expected CSET W3, condition')
    require(tail >> 26 == 0b000101 and start+8+4*signed(tail&0x3ffffff,26)==target,
            'expected a tail branch to the linked get_prefix')
    reference = (compare>>10)&4095
    condition = ((select>>12)&15)^1  # CSET is CSINC with the opposite condition.
    require(condition in (0,1), 'unsupported prefix layout flag')
    comparison = '=' if condition==0 else '≠'
    return f'def {symbol} (l : Fin 3) : Bool := decide (l.val {comparison} {reference})'


def wrong_layout(core, fid):
    from copy import deepcopy
    changed = dict(core, fns=list(core['fns']))
    changed['fns'][fid] = deepcopy(core['fns'][fid])
    count = 0
    def walk(node):
        nonlocal count
        if isinstance(node,dict):
            if 'Binary' in node:
                op,a,b=node['Binary']
                if 'Variant' in b['kind'] and a['kind']=={'Local':3}:
                    require(op in ('Eq','Ne'), 'unexpected layout relation')
                    node['Binary'][0] = 'Ne' if op=='Eq' else 'Eq'
                    count += 1
            for child in node.values(): walk(child)
        elif isinstance(node,list):
            for child in node: walk(child)
    walk(changed['fns'][fid]['ensures'])
    require(count==2,'missing public prefix layout controls')
    return changed


def compile_readers(stage, core, entries, paths, renderer=clauses):
    source = renderer(core, length_readers=True)
    modules = {'LengthSigned': compile_module(stage, 'LengthSigned', source, paths)}
    ids = bind(core)
    target = entries[ids['payload','get_prefix']][0]
    modes = []
    observations = {}
    negatives = []
    changed_specs = []
    refused = []
    for name, symbol in READERS:
        fid = ids['payload',name]
        entry = entries[fid]
        start, code = entry
        modes.append(wrapper(entry, target, symbol))
        observations[name] = dict(start=start, target=target, words=len(code)//4, machine_sha256=sha(code))
        for off, mask, what in ((0,2<<10,'layout constant'),(4,1<<12,'layout condition'),
                                (4,1,'argument register'),(8,1,'callee address')):
            word, = struct.unpack_from('<I',code,off)
            changed = bytearray(code)
            struct.pack_into('<I',changed,off,word^mask)
            mutated = symbol+str(off)+'_'+str(mask)
            info = dict(pc=start+off, old=word, new=word^mask, property=what)
            if what in ('argument register','callee address'):
                try:
                    wrapper((start,changed),target,mutated)
                except ValueError as error:
                    refused.append(info | dict(reason=str(error)))
                    continue
                raise ValueError('unbound reader register or tail target')
            negatives.append(wrapper((start,changed),target,mutated))
            negatives.extend([
                f'theorem {mutated}Differs : ∃ l : Fin 3,',
                f'    PrefixResult.getPrefix [0] 0 1 (LengthReaders.{symbol} l) ≠',
                f'    PrefixResult.getPrefix [0] 0 1 ({mutated} l) := by',
                '  first | exact ⟨0,by decide +kernel⟩ | exact ⟨1,by decide +kernel⟩ | exact ⟨2,by decide +kernel⟩'])
            refused.append(info | dict(theorem=mutated+'Differs'))
        kind = 'length' if name=='read_length' else 'count'
        tag = 1 if kind=='length' else 2
        alternate = renderer(wrong_layout(core,fid),length_readers=True)
        namespace = 'Changed'+symbol
        changed_specs.append(alternate.replace('import Utf8Pack','').replace('LengthSigned',namespace))
        negatives.extend([
            f'theorem {symbol}Source : LengthSigned.{kind}Post [0] 0 1 0 1 {tag} true ∧',
            f'    ¬{namespace}.{kind}Post [0] 0 1 0 1 {tag} true := by',
            f'  have original := LengthReaders.signed [0] 0 1 LengthReaders.Kind.{kind} {tag}',
            f'  have sample : PrefixNative.entry [0] 0 1 (LengthReaders.mode .{kind} {tag}) = some (0,1) := by',
            '    rw [PrefixNative.entryLink]; rfl',
            '  dsimp only at original',
            '  rw [sample] at original',
            '  refine ⟨original,?_⟩',
            f'  simp [{namespace}.{kind}Post,MakotoPkg.m_payload.sf_prefix]'])
    source = (HERE/'length_readers.lean.inc').read_text().replace('MACHINE_MODES','\n'.join(modes))
    modules['LengthReaders'] = compile_module(stage, 'LengthReaders', source, paths)
    checks = '\n'.join(['import LengthReaders',*changed_specs,'namespace Norito.Release.LengthControls',
                         *negatives,'end Norito.Release.LengthControls'])
    modules['LengthControls'] = compile_module(stage, 'LengthControls', checks, paths)
    return observations, modules, refused


def run(public_file, span_file, out):
    from release import string_results
    public, utf = archived(public_file)
    span, writer = archived(span_file)
    inputs = utf/'inputs'
    core_raw = (inputs/'core').read_bytes()
    image = Image(inputs/'image')
    stage = Path(tempfile.mkdtemp(prefix='proofs-',dir=out.resolve()))
    prefix = stage/'strings'
    prefix.mkdir()
    dependency = string_results.run(public_file, span_file, prefix)
    require(dependency['prefix_control_flow']['reachable_words'] +
            len(dependency['prefix_control_flow']['unreachable_word_offsets']) == dependency['entries']['get_prefix']['function_words']
            and dependency['image_sha256'] == sha(image.data),
            'missing prefix instruction coverage for the current image')
    write_json(prefix/'string-results.json', dependency)
    core = json.loads(core_raw)
    paths = [stage,prefix,prefix/'fixed',writer,utf,utf/'full-word',PIN/'.lake/build/lib/lean',utf/'block',utf/'block/words']
    check_archive(dependency, prefix, paths)
    entries, modules, changes = compile_readers(stage,core,image.core_entries(core),paths)
    result = dict(signed=dependency['signed'], image_sha256=sha(image.data), core_sha256=sha(core_raw),
                  proof_directory=stage.name, entries=entries, modules=modules, native_mutations=changes,
                  source_mutations=['lengthModeSource','countModeSource'],
                  prefix_receipt_sha256=sha((prefix/'string-results.json').read_bytes()),
                  theorem='Norito.Release.LengthReaders.verified',
                  domain='Three typed layouts, arbitrary mapped nonwrapping disjoint input, result and private stack, and 64-bit cursors.')
    check_archive(dependency, prefix, paths)
    check_archive(span, writer, paths)
    check_archive(public, utf, paths)
    result['compiled_modules'] = objects(stage, paths)
    result['stale_module_control'] = stale_archive_control(stage, paths)
    write_json(stage/'length-readers.json',result)
    write_json(out/'length-readers.json',result)
    return result


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('public',type=Path,help='verified utf8-result.json')
    parser.add_argument('span',type=Path,help='verified span-writer.json')
    parser.add_argument('out',type=Path)
    options = parser.parse_args()
    options.out.mkdir(parents=True,exist_ok=True)
    result = run(options.public,options.span,options.out)
    print('Verified length and count readers with', len(result['native_mutations']), 'machine controls')
