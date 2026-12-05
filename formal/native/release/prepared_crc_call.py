"""Bind the positive frame writer's CRC argument registers to the original owned Text."""
import argparse
import json
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from core_expr import Terms, num
from flow import PIN, signed
from frame_write import PathProof, bind
from macho import Image, require
from norito import sha, write_json
from release.acyclic_progress import compile_module
from release.checksum_domains import Sites, cases
from release.frame_seal_progress import bindings
from release.frame_success import actions
from release.frame_success_imports import validated_imports
from release.module_identity import assert_objects, closure
from release.prepared_assign import checked_generation
from release.string_results import archived


class Capture(Sites, PathProof):
    """Read X0, X1 and X2 immediately before executing the identified linked BL."""
    def call(self, dest):
        if dest == self.ids['crc']:
            require(self.crc_registers is None, 'second CRC call on one writer path')
            self.crc_registers = self.current_pc, tuple(self.reg[i].term for i in range(3))
        super().call(dest)


def native_registers(image, core):
    symbols, targets = bind(image, core)
    terms = Terms()
    sites = set()
    guards = set()
    route = num(0,2)
    for witness in cases('seal_frame'):
        cpu = Capture(image, targets, terms, 'seal_frame', witness)
        cpu.crc_registers = None
        guard, _ = cpu.result(symbols['seal_frame'])
        guards.add(guard)
        require((cpu.crc_registers is not None) == (cpu.events == ['crc', 'header', 'word']),
                'CRC handoff disagrees with the checked action sequence')
        if cpu.crc_registers is not None:
            sites.add(cpu.crc_registers)
            tag = 2
        else:
            require(cpu.events in ([], ['header','word']), 'unknown CRC-free seal route')
            tag = int(bool(cpu.events))
        route = terms.select(guard,num(tag,2),route)
    require(len(sites) == 1, 'expected a single CRC call and register expression')
    (site, registers), = sites
    word = int.from_bytes(image.read(site, 4), 'little')
    require(word >> 26 == 37 and site + 4 * signed(word % 2**26, 26) == targets['crc'],
            'wrong linked CRC call instruction')
    expression = bindings(terms, '⟨' + ', '.join(reg.name for reg in registers) + '⟩')
    return expression, bindings(terms,route.name), dict(pc=site, target=targets['crc'], bl=word, distinct_path_guards=len(guards))


def mutation_controls(image, core, site):
    """These supported single-word substitutions change each live argument or the target."""
    original = image.read(site-12, 16)
    expected = [0x8b140101, 0xd2800000, 0xaa1503e2]
    require(original[:12] == b''.join(w.to_bytes(4, 'little') for w in expected),
            'unrecognized CRC argument setup')
    choices = [('source',0,0x8b140121), ('destination',4,0xd2800020),
               ('size',8,0xaa1403e2), ('branch',12,0x14000001)]
    rejected = {}
    for label, offset, replacement in choices:
        class Changed:
            def __getattr__(self, name):
                return getattr(image, name)

            def symbol(self, name):
                addr, raw = image.symbol(name)
                where = site - 12 + offset - addr
                if 0 <= where < len(raw):
                    raw = raw[:where] + replacement.to_bytes(4, 'little') + raw[where+4:]
                return addr, raw
        try:
            native_registers(Changed(), core)
        except ValueError as error:
            require('contract' in str(error) or 'CRC' in str(error),
                    'mutation failed outside the caller contract: ' + str(error))
            rejected[label] = dict(pc=site-12+offset, replacement=replacement, error=str(error))
        else:
            raise ValueError('accepted changed CRC argument or BL: ' + label)
    return rejected


def run(inputs, prepared_file, frame_file, out):
    prepared, prior = archived(prepared_file)
    frame, frame_root = validated_imports(frame_file)
    image = Image(inputs/'image')
    core = json.loads((inputs/'core').read_bytes())
    require(prepared['image_sha256'] == frame['image_sha256'] == sha(image.data) and
            prepared['frame_receipt_sha256'] == sha(frame_file.read_bytes()) and
            sha((inputs/'core').read_bytes()) == prepared['signed']['checked_core_sha256'],
            'different prepared frame, Core, or linked native image')
    paths = [prior, prior/'imports', PIN/'.lake/build/lib/lean']
    deps = checked_generation(prepared,prior,paths,['PreparedFrame','PreparedFrameControls'])
    validated_imports(frame_file,paths=paths)
    name, projected = actions(image,core,'seal_frame')
    require((frame_root/(name+'.lean')).read_text() == projected,
            'native path predicates differ from the replayed frame action proof')
    expr, route, call = native_registers(image,core)
    controls = mutation_controls(image,core,call['pc'])
    out.mkdir(exist_ok=True, parents=True)
    stage = Path(tempfile.mkdtemp(dir=out.resolve(),prefix='proofs-'))
    search = [stage,*paths]
    source = (HERE/'prepared_crc_call.lean.inc').read_text().replace('REGISTER_PROJECTION',expr).replace('ROUTE_PROJECTION',route)
    proof = compile_module(stage,'PreparedCrcCall',source,search)
    linked = closure([stage/'PreparedCrcCall.olean'],search,artifact_roots=search)
    used = {name:identity for name,identity in linked.items() if name != 'PreparedCrcCall'}
    assert_objects({k:deps[k] for k in used},used)
    report = dict(proof_directory=stage.name, theorem='Norito.Release.PreparedCrcCall.input',
                  call=call, rejected_changes=controls, compiled_modules=linked, proof_sha256=proof,
                  image_sha256=prepared['image_sha256'], signed=prepared['signed'],
                  prepared_receipt_sha256=sha(prepared_file.read_bytes()), frame_receipt_sha256=sha(frame_file.read_bytes()))
    write_json(stage/'prepared-crc-call.json',report)
    write_json(out/'prepared-crc-call.json',report)
    return report


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('inputs','prepared','frame','out'):
        parser.add_argument(name,type=Path)
    args = parser.parse_args()
    print(run(args.inputs,args.prepared,args.frame,args.out)['theorem'])
