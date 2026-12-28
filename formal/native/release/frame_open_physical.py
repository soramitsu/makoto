"""Join the signed public frame reader to its loadable-image CRC execution and prove the returned Option."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import shutil
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from flow import PIN, words
from macho import Image, require
from norito import sha, write_json
from release import control_bounds, frame_open_registers, frame_open_source, header_contract
from release.acyclic_progress import compile_module
from release.composition_source import bind_source
from release.frame_success_imports import recompile
from release.header_writer import sat_module
from release.loadable_image import compare
from core_binding import assert_objects, closure, module_identity_sources
from release.prepared_assign import checked_generation
from release.prepared_frame import merge_imports
from release.string_results import archived


def read(path):
    return json.loads(path.read_bytes())


def reader_files(frame, source, image, core, entries):
    opened = frame/'frame-reader'
    header = frame/'header'
    bounds = header/'bounds'
    native = frame/'native-frame'
    reports = {}
    for key, path in [('opened',opened/'open-frame-source.json'),('headers',header/'header-source.json'),
                      ('native_frame',native/'frame-success-crc.json')]:
        require(sha(path.read_bytes()) == source['receipts'][key], 'changed '+key+' receipt')
        reports[key] = read(path)
        require(all(reports[key][k] == source[k] for k in ('core','image_sha256','ofuda')), 'mismatched '+key+' inputs')
    opened_report, header_report, native_report = (reports[key] for key in ('opened','headers','native_frame'))
    require(opened_report['signed_headers_sha256'] == source['receipts']['headers'] and
            opened_report['crc_caller_sha256'] == source['receipts']['native_frame'] and
            source['entries']['frame::open_frame'] == opened_report['theorem'] == 'Norito.Release.FrameOpen.physical',
            'different reader prerequisites or endpoint')
    fn, = (fn for fn in core['fns'] if fn['name'] == {'module':'frame','name':'open_frame'})
    post = header_contract.postcondition(core,fn,'openPost')
    output, paths = frame_open_source.native(image,core)
    require(sha(post.encode()) == opened_report['open_post_sha256'] and paths == opened_report['native'],
            'changed signed public postcondition or decoded return paths')
    text = lambda stem: (HERE/(stem+'.lean.inc')).read_text()
    # Each SAT-backed proof is replayed from the actual registered compiled source below.
    files = {
        'FrameOpenObserved':(opened/'observed',output),
        'FrameOpenCalls':(opened/'calls',frame_open_source.checksum_calls(image,core)),
        'FrameOpenSource':(opened,text('frame_open_source').replace('SIGNED_POST',post)),
        'FrameOpenLink':(opened,text('frame_open_link')),
        'FrameOpenMemory':(opened,text('frame_open_memory')),
        'FrameOpenChecksum':(native,text('frame_open_crc')),
        'HeaderObserved':(header,header_contract.native_module(image,entries)[0]),
        'HeaderLink':(header,text('header_link').replace('WRAPPER_PC',str(entries['inspect_header'][1]))
                                               .replace('HEADER_PC',str(entries['inspect_header_bounded'][1]))),
        'HeaderContracts':(header,header_contract.public_contracts(core,entries)),
        'ControlBounds':(bounds,text('ControlBounds')),
        'audit.Norito.FramePadding':(PIN/'.lake/build/lib/lean',(PIN/'audit/Norito/FramePadding.lean').read_text()),
    }
    for name, identity in opened_report['modules'].items():
        require(sha(files[name][1].encode()) == identity['source'], 'different signed reader projection '+name)
    for name, key in [('HeaderObserved','projection_sha256'),('HeaderLink','source_native_join_sha256'),
                      ('HeaderContracts','generated_postconditions_sha256')]:
        require(sha(files[name][1].encode()) == header_report[key], 'different signed header projection '+name)
    require(sha(files['FrameOpenChecksum'][1].encode()) == native_report['modules']['FrameOpenChecksum'] and
            sha((native/'FrameOpenChecksum.olean').read_bytes()) == native_report['module_sha256']['FrameOpenChecksum'],
            'substituted read-only slice contract')
    bounds_report = read(bounds/'bounds.json')
    stream_report = read(header/'header/streaming-header.json')
    require(bounds_report['image_sha256'] == stream_report['image_sha256'] == source['image_sha256'],
            'different image in native header progress certificates')
    transitive = (bounds/'Transitive.lean').read_text()
    rows, accepted = control_bounds.rank_words(image,False)
    imports, probes = control_bounds.linkage(image)
    stops = [pc for pc, name in imports.items() if name in ('_exit','___stack_chk_fail')]
    array = lambda values: '#['+','.join(map(str,sorted(values)))+']'
    env = '⟨'+','.join(map(array,(image.starts,imports,stops,probes)))+'⟩'
    require(('def env : Env := '+env+'\n') in transitive and
            ('def imageTable : Table := '+control_bounds.table_source(rows)+'\n') in transitive and
            ('def entryBounds : List (Nat × Nat) := ['+','.join(f'({p},{n})' for p,n in accepted.items())+']\n') in transitive and
            sha(transitive.encode()) == bounds_report['transitive']['source_sha256'], 'different machine progress table')
    files['Transitive'] = bounds,transitive
    stream = (header/'header/StreamingHeader.lean').read_text()
    require(sha(stream.encode()) == stream_report['source_sha256'] and text('streaming_header') in stream and
            all(f'def {name} : Array Nat := #{words(entries[key][2])}\n' in stream for name,key in
                [('wrapper','inspect_header'),('header','inspect_header_bounded'),('readWordCode','read_word')]),
            'different machine header or nested leaf words')
    files['StreamingHeader'] = header/'header',stream
    assertions = {n:{k:v[k] for k in ('cnf','lrat')} for n,v in opened_report['modules'].items() if 'cnf' in v}
    assertions['HeaderObserved'] = dict(cnf=header_report['dimacs_sha256'],lrat=header_report['lrat_sha256'])
    return files,assertions,paths


def run(frame_file, full_file, image_file, out):
    frame_receipt = read(frame_file)
    generation = frame_receipt['proof_directory']
    require(generation.startswith('proofs-') and Path(generation).name == generation, 'invalid reader proof directory')
    frame = frame_file.parent/generation
    source = read(frame/'frame-contracts.json')
    require(frame_receipt == source|{'proof_directory':generation}, 'different archived frame receipt')
    inputs = frame/'inputs'
    image,core,entries,identity = header_contract.inputs(image_file,*(inputs/k for k in ['core','artifact','ofuda','definitions']))
    full, crc = archived(full_file)
    require(full['helper'] == 'Norito.Release.CrcFullRead.fromCall' and
            full['every_return'] == 'Norito.Release.CrcFullRead.refines', 'different physical CRC theorem')
    baseline = Image(inputs/'image')
    packaging = compare(baseline,image)
    require(sha(image.data) == full['image_sha256'] and
            sha(baseline.data) == source['image_sha256'] == full['packaging']['reference_image_sha256'] and
            packaging['uuid'] == full['packaging']['uuid'] and
            all(source[k] == identity[k] for k in ('core','ofuda','definitions')), 'different package or source')
    signed = bind_source(image,*(inputs.joinpath(k).read_bytes() for k in ('core','artifact','ofuda','source-replay.jsonl')))
    require(signed == full['signed'] == source['source'], 'different authenticated source replay')
    require(sha(image.symbol('_mk_crc64_xz_copy')[1]) == full['helper_sha256'], 'different CRC helper')
    support = PIN/'.lake/build/lib/lean'
    crcpaths = [crc,crc/'imports',support]
    checked = checked_generation(full,crc,crcpaths,['PreparedCrcMachine'])
    files,assertions,native = reader_files(frame,source,image,core,entries)
    artifacts = {}
    for name,(root,source_text) in files.items():
        rel = Path(*name.split('.'))
        source_path = ((PIN/rel) if root==support else root/rel).with_suffix('.lean')
        require(source_path.read_text() == source_text, 'changed reader import '+name)
        artifacts[name] = dict(source_sha256=sha(source_text.encode()),object_sha256=sha((root/rel).with_suffix('.olean').read_bytes()))
    registers, call = frame_open_registers.projection(image,core)
    require(call['callee'] == image.address('_mk_crc64_xz_copy') and call['bl'] == 0x94001677,
            'wrong reader BL or CRC entry')
    footprint = frame_open_registers.header_stack(image,entries)
    controls = frame_open_registers.controls(image,core)
    out.mkdir(exist_ok=True,parents=True)
    with tempfile.TemporaryDirectory(dir=out,prefix='.checking-') as tmp:
        stage = Path(tmp)/'proofs'
        stage.mkdir()
        root = stage/'imports'
        bound = merge_imports(root,[(checked,crcpaths),*(({name:identity},[files[name][0]]) for name,identity in artifacts.items())])
        for name,assertion in assertions.items():
            target = stage/'assertions'/name
            target.mkdir(parents=True)
            for key,filename in [('cnf','problem.cnf'),('lrat','refutation.lrat')]:
                old = files[name][0]/filename
                require(sha(old.read_bytes()) == assertion[key], 'different '+name+' '+filename)
                shutil.copyfile(old,target/filename)
        def rebuild(name):
            recompile(name,root,stage,artifacts[name],assertions.get(name))
            print('Replayed',name,flush=True)
        with ThreadPoolExecutor(max_workers=2) as pool:
            list(pool.map(rebuild,sorted(files)))
        shutil.rmtree(stage/'rebuild')
        sat = sat_module(stage/'registers','OpenRegisters',registers,[root])
        paths = [stage,stage/'registers',root]
        compile_module(stage,'OpenPhysical',(HERE/'frame_open_physical.lean.inc').read_text(),paths)
        modules = closure([stage/'OpenPhysical.olean'],paths,artifact_roots=paths)
        new = {'OpenPhysical','OpenRegisters'}
        require({'CrcFullRead','FrameOpenMemory','HeaderObserved','FrameOpenCalls','CrcWideResult'} <= set(modules),
                'missing selected native input')
        used = {k:v for k,v in modules.items() if k not in new}
        assert_objects({k:bound[k] for k in used},used)
        archive_files = {str(p.relative_to(HERE)):sha(p.read_bytes()) for p in module_identity_sources()}
        archive = Path(tempfile.mkdtemp(dir=out,prefix='proofs-'))
        stage.replace(archive)
        report = dict(proof_directory=archive.name, entry='frame::open_frame', theorem='Norito.Release.OpenPhysical.returned',
                      existence='Norito.Release.OpenPhysical.terminates', registers='Norito.Release.OpenPhysical.registers',
                      signed=signed,image_sha256=sha(image.data),reference_image_sha256=sha(baseline.data),
                      helper_sha256=full['helper_sha256'],crc_table_sha256=full['crc_table_sha256'],
                      frame_receipt_sha256=sha(frame_file.read_bytes()),full_crc_receipt_sha256=sha(full_file.read_bytes()),
                      verifier_sources=archive_files | {path.name:sha(path.read_bytes()) for path in
                                        (Path(__file__),HERE.parent/'core_binding.py',
                                         HERE/'frame_open_registers.py',HERE/'frame_open_physical.lean.inc')},
                      call=call, stack_bytes=footprint, native=native, compiled_modules=modules, recompiled_reader=sorted(files),
                      assertions=assertions|{'OpenRegisters':sat}, mutation_controls=controls,
                      domain='Valid initialized immutable nonwrapping slice descriptors, disjoint 24-byte result, mapped private stack, '
                             'normal Darwin ARM64 execution. Caller and bounded-header private scratch is abstracted. '
                             'For any scratch contents the CRC reads the original input and every return gives the signed Option.')
        write_json(archive/'frame-open-physical.json',report)
        write_json(out/'frame-open-physical.json',report)
    return report


if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    for key in ('frame','full_crc','image','out'):
        parser.add_argument(key,type=Path)
    a=parser.parse_args()
    print(run(a.frame.resolve(),a.full_crc.resolve(),a.image.resolve(),a.out.resolve())['theorem'])
