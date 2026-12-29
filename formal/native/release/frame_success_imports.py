"""Reproduce the exact Lean import closure of the signed frame writer and its physical CRC helper."""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from core_binding import assert_objects, closure, replay, run_checker, CRC_HELPER, crc_read_sources, frame_observation
from macho import PIN, require
from norito import bind_source, sha, write_json
from release.header_writer import actions, admission, parts_source
from release.header_contract import inputs as bind_inputs
from release.string_results import archived

ENDPOINT = 'FrameSuccessCrc'
LIB = PIN / '.lake/build/lib/lean'
RECEIPTS = {
    'native_frame':'native-frame/frame-success-crc.json', 'native_crc':'native/crc-copy/crc64-copy-result.json',
    'success':'success/frame-success.json', 'word':'word/frame-word.json', 'writers':'writers/header-writer.json',
    'headers':'header/header-source.json', 'primitives':'primitives/frame-primitives.json',
}


def release_paths(frame):
    native, success, writer = frame/'native-frame', frame/'success', frame/'writers'
    crc = frame/'native/crc-copy'
    return [native, success, *(success/n for n in ('seal_frame-actions','seal_frame-domain',
            'write_frame-actions','write_frame-domain')), frame/'word', frame/'word/native', writer,
            *(writer/n for n in ('Plain','Padded','word','bits','seal_frame','write_frame',
                                 'physical/Plain','physical/Padded')), frame/'header', frame/'primitives',
            frame/'primitives/offset', frame/'primitives/crc', crc, crc/'machine', crc.parent/'direct-qualified', LIB]


def frame_inputs(file, prepared_file):
    outer = json.loads(file.read_bytes())
    generation = outer['proof_directory']
    require(Path(generation).name == generation and generation.startswith('proofs-'), 'invalid frame proof directory')
    frame = file.parent/generation
    require(json.loads((frame/file.name).read_bytes()) == {k:v for k,v in outer.items() if k!='proof_directory'},
            'different archived frame receipt')
    caller, _ = archived(prepared_file)
    source = frame/'inputs'
    image, core, _, ids = bind_inputs(*(source/n for n in ('image','core','artifact','ofuda','definitions')))
    signed = bind_source(image, (source/'core').read_bytes(), (source/'artifact').read_bytes(),
                         (source/'ofuda').read_bytes(), (source/'source-replay.jsonl').read_bytes())
    require(signed == outer['source'] == caller['signed'] and
            all(ids[k]==outer[k] for k in ('image_sha256','core','ofuda','definitions')) and
            ids['image_sha256']==caller['image_sha256'], 'frame archive and prepared encoder identify different signed inputs')
    require(outer['entries']['frame::seal_frame']=='Norito.Release.FrameSuccess.sealNative' and
            caller['theorem']=='Norito.Release.PreparedSeal.encodePrepared' and
            caller['library_theorem']=='Norito.Release.PreparedSeal.encode', 'different public writer endpoint')
    reports = {}
    for key, path in RECEIPTS.items():
        data = (frame/path).read_bytes()
        require(sha(data)==outer['receipts'][key], 'changed archived '+key+' receipt')
        reports[key] = json.loads(data)
        require(reports[key]['image_sha256']==ids['image_sha256'], 'different image in '+key)
        for field in ('core','ofuda'):
            if field in reports[key]:
                require(reports[key][field]==ids[field], 'different '+field+' in '+key)
    expected_frame = {k:outer[k] for k in ('core','image_sha256','ofuda')}
    expected_frame['receipts'] = {k:outer['receipts'][k] for k in ('headers','primitives','writers','word','success')}
    require(json.loads((frame/'native-frame/frame-caller.json').read_bytes())==expected_frame,
            'different signed input or child receipt for the frame caller')
    public = reports['native_frame']
    require(public['entries']['frame::seal_frame']==outer['entries']['frame::seal_frame'] and
            public['dependencies']=={'frame':sha((frame/'native-frame/frame-caller.json').read_bytes()),
                                     'public_writers':outer['receipts']['success'],'native_crc':outer['receipts']['native_crc']},
            'different bound public caller or physical CRC receipt')
    return frame, outer, caller, reports, image, core


def materialize(frame, root, expected_prepared):
    """Resolve the original search order with the exact Lean texts of the four copied audit objects."""
    original = release_paths(frame)
    with tempfile.TemporaryDirectory(prefix='norito-frame-audit-') as tmp:
        overlay = Path(tmp)
        for name in ('Crc64Contract','Crc64Machine','Crc64Residual','Crc64Schedule'):
            rel = Path('audit/Norito')/(name+'.olean')
            target = overlay/rel
            target.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(original[0]/rel,target)
            shutil.copyfile((PIN/rel).with_suffix('.lean'),target.with_suffix('.lean'))
            owner = frame/'primitives' if name=='Crc64Contract' else frame/'native/crc-copy/machine'
            require(target.read_bytes()==(owner/rel).read_bytes(), 'substituted audit object '+name)
        paths = [overlay,*original]
        found = closure([original[0]/(ENDPOINT+'.olean')],paths,artifact_roots=paths)
        shared = sorted(set(expected_prepared)&set(found))
        require({'MakotoPkg.Defs','FramePrimitiveProjection','SealWriterRefusal'} <= set(shared),
                'missing common frame and encoder imports')
        assert_objects({k:expected_prepared[k] for k in shared},{k:found[k] for k in shared})
        origins = {}
        for name, identity in found.items():
            rel = Path(*name.split('.')).with_suffix('.olean')
            base = next(p for p in paths if (p/rel).is_file() and sha((p/rel).read_bytes())==identity['object_sha256'])
            obj = base/rel
            src = ((PIN/rel) if base==LIB else obj).with_suffix('.lean')
            require(sha(src.read_bytes())==identity['source_sha256'], 'different resolved text for '+name)
            target = root/rel
            target.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(src,target.with_suffix('.lean'))
            shutil.copyfile(obj,target)
            if base!=overlay:
                origins[name] = obj
        assert_objects(found, closure([root/(ENDPOINT+'.olean')],[root],artifact_roots=[root]))
        return found, origins, shared


def sources_and_assertions(frame, reports, image, core, compiled, origins):
    from core_binding import encoded, run_checker
    from release.header_writer import primitive_modules
    native, crc = reports['native_frame'], reports['native_crc']
    expected, objects, assertions = {}, dict(native['module_sha256']), {}
    expected.update(crc['modules'])
    objects.update(crc['module_sha256'])
    objects['Crc64Image'] = crc['machine_sha256']
    for report in ('success','writers'):
        for name, entry in reports[report]['modules'].items():
            if name in native['modules']:
                require(sha((frame/report/(name+'.lean')).read_bytes())==entry['source'],
                        'changed shadowed '+report+' source '+name)
            expected[name] = entry['source']
            if 'cnf' in entry:
                assertions[name] = (entry['cnf'],entry['lrat'])
    expected.update(native['modules'])
    physical = frame/'writers/physical/link-slot-header.json'
    require(sha(physical.read_bytes())==reports['writers']['physical_receipt_sha256'],'changed physical header receipt')
    for row in json.loads(physical.read_bytes())['paths'].values():
        name = row['module']
        expected[name] = row['proof_source_sha256']
        # The old physical receipt records the LRAT. Recompilation also requires Lean's exact fresh DIMACS.
        assertions[name] = (sha((origins[name].parent/'problem.cnf').read_bytes()),row['replayed_lrat_sha256'])
    for key, entry in reports['primitives']['checks'].items():
        name = 'Native'+key.capitalize()
        expected[name] = entry['theorem_sha256']
        assertions[name] = (entry['cnf_sha256'],entry['lrat_sha256'])
    word = reports['word']['native']
    expected.update(FrameWordSource=reports['word']['proof'],FrameWordRange=word['source'],
                    FramePrimitiveSource=reports['primitives']['source_join_sha256'],
                    HeaderSource=reports['headers']['source_equivalence_sha256'])
    assertions['FrameWordRange'] = (word['cnf'],word['lrat'])
    primitive, _ = primitive_modules(image, core)
    _, data = image.symbol('_mk_crc64_xz_copy')
    layout = run_checker('crc64_machine', ['layout'], [data])
    plan = json.loads(run_checker('release/crc_bindings', ['layout'], [data, layout]))
    templates = Path(__file__).resolve().parent / 'link_marks'
    packet = run_checker('release/link_marks', ['--crc-vec'], [data, encoded(plan['window'])],
                         trailing=[templates/'CrcVector.lean.inc', templates/'CrcBlock.lean.inc'])
    vector, _, _ = json.loads(packet)
    generated = {
        'FramePrimitiveProjection':primitive['FramePrimitiveProjection'],
        'Flow':(HERE.parent/'Flow.lean').read_text(),'GuardModel':'import Flow\n'+(HERE/'guards.lean.inc').read_text(),
        'LinkRegister':(HERE/'link_register.lean.inc').read_text(),'LinkSlotMemory':(HERE/'link_slot_memory.lean.inc').read_text(),
        'CrcCopySlotModel':(HERE/'link_slot_memory_crc.lean.inc').read_text(),'CrcCopyVector':vector,
        'HeaderWire':(HERE/'header_wire.lean.inc').read_text(),'FrameSuccessParts':parts_source(),
        'MakotoPkg.Defs':(frame/'inputs/definitions').read_text(),
    }
    for name,suffix in [('FrameSuccessCrc','crc'),('FrameSuccessCalls','calls'),
                        ('FrameSuccessPhysical','physical'),('FrameSuccessLink','link')]:
        generated[name] = (HERE/('frame_success_'+suffix+'.lean.inc')).read_text()
    for mode in ('seal_frame','write_frame'):
        for name,text in [actions(image,core,mode),admission(mode)]:
            generated[name] = text
    for name, text in generated.items():
        expected[name] = sha(text.encode())
    for name, identity in compiled.items():
        if name.startswith(('Makoto.','audit.')):
            expected[name] = sha((PIN/Path(*name.split('.'))).with_suffix('.lean').read_bytes())
        require(name in expected or name in objects,'unbound source and compiled object: '+name)
        if name in expected:
            require(identity['source_sha256']==expected[name],'archived source differs from release: '+name)
        if name in objects:
            require(identity['object_sha256']==objects[name],'compiled object differs from release: '+name)
    return {n:{'cnf':c,'lrat':l} for n,(c,l) in assertions.items() if n in compiled}


def recompile(name, root, stage, expected, assertion):
    rel = Path(*name.split('.'))
    work = stage/'rebuild'/rel
    work.mkdir(parents=True)
    source = (root/rel).with_suffix('.lean')
    out = work/(rel.name+'.olean')
    flags = []
    env = dict(os.environ,LEAN_PATH=str(root))
    if name=='MakotoPkg.Defs':
        flags = ['-DautoImplicit=false','-Dlinter.unusedVariables=false','-DmaxRecDepth=4096']
    setup = (PIN/'.lake/build/ir'/rel).with_suffix('.setup.json')
    if name.startswith('Makoto.') and setup.is_file():
        flags = ['--setup',str(setup)]
    if assertion:
        witness = stage/'assertions'/name
        flags.append('-Dsat.solver='+str(HERE.parent/'core_lrat.sh'))
        env.update(MAKOTO_CORE_REPLAY_DIR=str(witness),MAKOTO_CORE_LRAT_DIR=str(work))
    result = subprocess.run(['lean','-j1',*flags,'-DwarningAsError=true','-R',str(root),'-o',str(out),str(source)],
                            cwd=PIN,env=env,capture_output=True,text=True)
    require(result.returncode==0,name+' failed to rebuild: '+(result.stdout+result.stderr)[-3000:])
    require(sha(out.read_bytes())==expected['object_sha256'],'compiled source differs from archived object: '+name)
    if assertion:
        for key,filename in [('cnf','problem.cnf'),('lrat','refutation.lrat')]:
            require(sha((work/filename).read_bytes())==assertion[key],name+' replay regenerated different '+filename)
        replay(work/'problem.cnf',work/'refutation.lrat')
    shutil.rmtree(work)


def validated_imports(manifest_file, *, paths=None, frame_file=None, prepared_file=None):
    """Check the import actually selected on a consumer's LEAN_PATH and its source receipts."""
    report, stage = archived(manifest_file)
    root = stage/'modules'
    selected = [root] if paths is None else list(paths)
    assert_objects(report['compiled_modules'],closure([root/(ENDPOINT+'.olean')],selected,artifact_roots=[root,*selected]))
    for file,key in [(frame_file,'frame_receipt_sha256'),(prepared_file,'prepared_receipt_sha256')]:
        if file is not None:
            require(sha(file.read_bytes())==report[key], 'different upstream receipt: '+key)
    require(report['recompiled_modules']==sorted(report['compiled_modules']),'incomplete compiler replay inventory')
    require(report['theorem']=='Norito.Release.FrameSuccess.sealNative','different frame success result')
    expected_sat = {name for name in report['compiled_modules'] if any(line.lstrip().startswith('bv_decide ')
                    for line in (root/Path(*name.split('.'))).with_suffix('.lean').read_text().splitlines())}
    require(set(report['assertions'])==expected_sat, 'incomplete frame SAT evidence inventory')
    for name,assertion in report['assertions'].items():
        folder = stage/'assertions'/name
        require(name in report['compiled_modules'] and
                sha((folder/'problem.cnf').read_bytes())==assertion['cnf'] and
                sha((folder/'refutation.lrat').read_bytes())==assertion['lrat'],'changed archived SAT replay: '+name)
    return report, root


def run(frame_file, prepared_file, out):
    from core_binding import stale_archive_control
    frame, report, prepared, receipts, image, core = frame_inputs(frame_file,prepared_file)
    out.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryDirectory(dir=out,prefix='.checking-') as tmp:
        stage = Path(tmp)/'proofs'
        root = stage/'modules'
        compiled, origins, shared = materialize(frame,root,prepared['compiled_modules'])
        assertions = sources_and_assertions(frame,receipts,image,core,compiled,origins)
        for name, assertion in assertions.items():
            dest = stage/'assertions'/name
            dest.mkdir(parents=True)
            for key,filename in [('cnf','problem.cnf'),('lrat','refutation.lrat')]:
                original = origins[name].parent/filename
                require(sha(original.read_bytes())==assertion[key], 'different '+filename+' receipt for '+name)
                shutil.copyfile(original,dest/filename)
        def rebuild(name):
            recompile(name,root,stage,compiled[name],assertions.get(name))
        with ThreadPoolExecutor(max_workers=2) as workers:
            jobs = {workers.submit(rebuild,name):name for name in sorted(compiled)}
            try:
                for job in as_completed(jobs):
                    job.result()
                    print('Replayed '+jobs[job],flush=True)
            except Exception:
                for job in jobs:
                    job.cancel()
                raise
        shutil.rmtree(stage/'rebuild')
        subprocess.run(['leanchecker',ENDPOINT],cwd=PIN,env=dict(os.environ,LEAN_PATH=str(root)),check=True)
        stale = stale_archive_control(root,[root])
        archive = Path(tempfile.mkdtemp(dir=out,prefix='proofs-'))
        stage.replace(archive)
        result = dict(proof_directory=archive.name,theorem=report['entries']['frame::seal_frame'],
                      signed=report['source'],image_sha256=report['image_sha256'],compiled_modules=compiled,
                      prepared_common_modules=shared,recompiled_modules=sorted(compiled),assertions=assertions,
                      stale_module_control=stale,frame_receipt_sha256=sha(frame_file.read_bytes()),
                      prepared_receipt_sha256=sha(prepared_file.read_bytes()),physical_crc_receipt_sha256=report['receipts']['native_crc'])
        write_json(archive/'frame-success-imports.json',result)
        write_json(out/'frame-success-imports.json',result)
    checked,_ = validated_imports(out/'frame-success-imports.json')
    return checked


def entry_check(mode, value, *files):
    from core_binding import encoded, run_checker
    return json.loads(run_checker('release/entry_archive', [mode], [encoded(value), *files]))


def checked_generation(report, root, paths, names):
    seeds = [root / (name + '.olean') for name in names]
    modules = closure(seeds, paths, artifact_roots=paths)
    assert_objects(report['compiled_modules'], modules)
    return modules


def merge_generations(dest, dependencies):
    """Copy the first resolved object for each name after checking the shared identities."""
    rows, shared = entry_check('merge', [modules for modules, _ in dependencies])
    dest.mkdir()
    identities = {}
    for name, group, identity in rows:
        require(all(part.isidentifier() for part in name.split('.')), 'invalid module name')
        rel = Path(*name.split('.'))
        roots = dependencies[group][1]
        obj = next(((root / rel).with_suffix('.olean') for root in roots
                    if (root / rel).with_suffix('.olean').is_file()), None)
        require(obj is not None, 'missing checked module ' + name)
        src = ((PIN / rel) if obj.is_relative_to(LIB) else obj).with_suffix('.lean')
        require(sha(obj.read_bytes()) == identity['object_sha256'] and
                sha(src.read_bytes()) == identity['source_sha256'], 'different linked proof input ' + name)
        target = (dest / rel).with_suffix('.olean')
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(obj, target)
        shutil.copyfile(src, target.with_suffix('.lean'))
        identities[name] = identity
    return identities, shared


def merge_imports(dest, dependencies):
    return merge_generations(dest, dependencies)[0]


def compose(mode, out, frame_file, checked_paths, dependencies, receipt):
    """Replay each linked composition against the objects Lean actually resolves."""
    from core_binding import stale_archive_control
    from release.acyclic_progress import compile_module

    out.mkdir(parents=True, exist_ok=True)
    stage = Path(tempfile.mkdtemp(prefix='proofs-', dir=out.resolve()))
    imports = stage / 'imports'
    bound, shared = merge_generations(imports, dependencies)
    search = [stage, imports, LIB]
    validated_imports(frame_file, paths=search if checked_paths is None else checked_paths)
    endpoint = 'PreparedFrame' if mode == 'frame' else 'PreparedAssign'
    control = endpoint + 'Controls'
    proof = compile_module(stage, endpoint, (HERE / f'prepared_{mode}.lean.inc').read_text(), search)
    tests = compile_module(stage, control, (HERE / f'prepared_{mode}_controls.lean.inc').read_text(), search)
    seeds = [stage / (name + '.olean') for name in (endpoint, control)]
    resolved = closure(seeds, search, artifact_roots=search)
    expected = entry_check(mode + '-imports', [bound, resolved])
    used = {name: item for name, item in resolved.items() if name not in (endpoint, control)}
    assert_objects(expected, used)
    receipt.update(proof_directory=stage.name, proof_sha256=proof, control_sha256=tests,
                   shared_modules=shared, compiled_modules=resolved,
                   stale_module_control=stale_archive_control(stage, search))
    if mode == 'frame':
        receipt['input_modules'] = len(bound)
    for directory in (stage, out):
        write_json(directory / f'prepared-{mode}.json', receipt)
    return receipt


def prepared_frame(public_file, text_file, start_file, seal_file, prepared_file, frame_file, out):
    from core_binding import check_archive

    public, utf = archived(public_file)
    text, writer = archived(text_file)
    start, init = archived(start_file)
    seal, end = archived(seal_file)
    prepared, sequence = archived(prepared_file)
    frame, frame_root = validated_imports(frame_file, prepared_file=prepared_file)
    hashes = dict(public=sha(public_file.read_bytes()), text=sha(text_file.read_bytes()),
                  start=sha(start_file.read_bytes()), seal=sha(seal_file.read_bytes()),
                  prepared=sha(prepared_file.read_bytes()), frame=sha(frame_file.read_bytes()))
    receipt = entry_check('frame', dict(public=public, text=text, start=start, seal=seal,
                                        prepared=prepared, frame=frame, hashes=hashes))
    paths = [sequence, init, init / 'bits', end, end / 'callee', writer, writer / 'span',
             utf, utf / 'full-word', LIB, utf / 'block', utf / 'block/words']
    checked = check_archive(prepared, sequence, paths)
    dependencies = [(checked, paths), (frame['compiled_modules'], [frame_root])]
    return compose('frame', out, frame_file, None, dependencies, receipt)


def prepared_assign(assignment_file, prepared_file, frame_file, out):
    assignment, assign_dir = archived(assignment_file)
    prepared, prepared_dir = archived(prepared_file)
    hashes = dict(assignment=sha(assignment_file.read_bytes()), prepared=sha(prepared_file.read_bytes()),
                  frame=sha(frame_file.read_bytes()))
    receipt = entry_check('assign', dict(assignment=assignment, prepared=prepared, hashes=hashes),
                          (HERE / 'prepared_frame.lean.inc').read_bytes())
    frame_paths = [prepared_dir, prepared_dir / 'imports', LIB]
    frame_modules = checked_generation(prepared, prepared_dir, frame_paths, ['PreparedFrame', 'PreparedFrameControls'])
    assign_paths = [assign_dir, prepared_dir / 'imports', LIB]
    assign_modules = checked_generation(assignment, assign_dir, assign_paths, ['TextAssignResult', 'TextAssignControl'])
    dependencies = [(frame_modules, frame_paths), (assign_modules, assign_paths)]
    return compose('assign', out, frame_file, frame_paths, dependencies, receipt)


def crc_imports(phase, bound, compiled):
    from core_binding import encoded

    pair = run_checker('release/crc_schedule', ['imports'], [encoded(dict(phase=phase, bound=bound, compiled=compiled))])
    assert_objects(*json.loads(pair))


def crc_reader(phase, image, frame, out, **files):
    """Compile the lifted read-only helper in the original Lean import order."""
    from core_binding import encoded
    from macho import Image
    from release.acyclic_progress import compile_module

    binary = Image(image)
    parent, root = validated_imports(frame)
    facts = dict(phase=phase, frame=parent, frame_pin=sha(frame.read_bytes()))
    prior, previous = {}, {}
    for label, path in files.items():
        prior[label], previous[label] = archived(path)
        facts[label] = prior[label]
        facts[label+'_pin'] = sha(path.read_bytes())
    if phase == 'suffix':
        facts['table_pin'] = sha(binary.read(binary.address('_mk_crc64_byte'), 2048))
    packet = run_checker('release/crc_schedule', ['bind'], [
        binary.symbol(CRC_HELPER)[1], encoded(facts), (HERE/'crc_schedule/contracts.json').read_bytes(), binary.data])
    report = json.loads(packet)
    models = crc_read_sources(binary, phase)
    report.update(models['detail'])
    out.mkdir(parents=True, exist_ok=True)
    stage = Path(tempfile.mkdtemp(prefix='proofs-', dir=out.resolve()))
    search = [stage, root, LIB]
    bound = parent['compiled_modules']
    if phase in ('entry', 'suffix'):
        search[1:1] = [previous['prior']] if phase == 'entry' else [previous['entry'], previous['prior']]
        key, dependency = ('prior', 'CrcReadLaneTail') if phase == 'entry' else ('entry', 'CrcReadEntry')
        bound = checked_generation(prior[key], previous[key], search, [dependency])

    # Lane and wide first recompile their predecessor(s) from the linked words.
    predecessor = {'lane_tail':'CrcReadSchedule', 'wide':'CrcReadLaneTail'}.get(phase)
    for _, name, source in models['modules']:
        if predecessor:
            require((previous['prior']/(name+'.lean')).read_text() == source, 'different linked CRC projection')
        proof = compile_module(stage, name, source, search)
        if phase != 'wide':
            report['proof_sha256'] = proof
        if name == predecessor:
            bound = checked_generation(prior['prior'], stage, search, [name])
            if phase == 'lane_tail':
                crc_imports('schedule', parent['compiled_modules'], bound)
            predecessor = None
    endpoint = models['modules'][-1][1]
    compiled = closure([stage/(endpoint+'.olean')], search, artifact_roots=search)
    crc_imports(phase, bound, compiled)
    if 'controls' in models:
        report['mutation_source_sha256'] = compile_module(stage, 'CrcReadSuffixControls', models['controls'], search)
    report.update(proof_directory=stage.name, compiled_modules=compiled)
    for directory in (stage, out):
        write_json(directory/('crc-read-'+phase.replace('_', '-')+'.json'), report)
    return report


def crc_generations(receipts, roots):
    """Resolve each endpoint with precisely its original search roots."""
    prepared = roots['prepared']
    caller = [roots['caller'], prepared, prepared/'imports', LIB]
    assign = [roots['assignment'], roots['assignment']/'imports', LIB]
    suffix = [roots['suffix'], roots['entry'], roots['lane'], roots['frame'], LIB]
    wide = [roots['wide'], roots['frame'], LIB]
    for key, paths, names in (
        ('caller', caller, ['PreparedCrcCall']),
        ('assignment', assign, ['PreparedAssign', 'PreparedAssignControls']),
        ('suffix', suffix, ['CrcReadSuffix']),
        ('wide', wide, ['CrcWideResult']),
    ):
        yield checked_generation(receipts[key], roots[key], paths, names), paths


def crc_writer(phase, inputs, prepared, frame, out, loadable_image=None, **files):
    """Supply the checked objects and machine observations for the two encoder endpoints."""
    from core_binding import encoded, stale_archive_control
    from macho import Image
    from norito import compare_loader
    from release.acyclic_progress import compile_module
    from release.header_writer import render

    receipts, roots, pins = {}, {}, {}
    for key, path in dict(files, prepared=prepared, frame=frame).items():
        raw = path.read_bytes()
        receipts[key], roots[key] = validated_imports(path) if key == 'frame' else archived(path)
        require(json.loads(raw) == receipts[key], 'changed CRC receipt '+key)
        pins[key] = sha(raw)
    core_bytes = (inputs/'core').read_bytes()
    core = json.loads(core_bytes)
    reference = inputs/'image'
    image = Image(reference)
    out.mkdir(parents=True, exist_ok=True)
    stage = Path(tempfile.mkdtemp(prefix='proofs-', dir=out.resolve()))
    if phase == 'caller':
        ids = dict(image_sha256=sha(image.data), core=sha(core_bytes), **pins)
        report = json.loads(render('crc-inputs', dict(ids=ids, prior=receipts['prepared'], frame=receipts['frame'])))
        prior = roots['prepared']
        search = [prior, prior/'imports', LIB]
        bound = checked_generation(receipts['prepared'], prior, search, ['PreparedFrame', 'PreparedFrameControls'])
        validated_imports(frame, paths=search)
        name, source = actions(image, core, 'seal_frame')
        require((roots['frame']/(name+'.lean')).read_text() == source, 'different CRC caller predicates')
        projection, call = frame_observation(image, core, 'crc-writer')
        controls = frame_observation(image, core, 'writer-controls', call['pc'])
        search.insert(0, stage)
        endpoint, filename = 'PreparedCrcCall', 'prepared-crc-call.json'
        proof = compile_module(stage, endpoint, projection, search)
        report.update(call=call, rejected_changes=controls, proof_sha256=proof)
    else:
        dependencies = list(crc_generations(receipts, roots))
        facts = dict(receipts, pins=pins, reference=sha(image.data), core=sha(core_bytes), packaging=None)
        if loadable_image is not None:
            comparison = stage/'loadable-image.json'
            facts['packaging'] = compare_loader(reference, loadable_image, files['caller'], pins['caller'], comparison)
            facts['comparison'] = sha(comparison.read_bytes())
            image = Image(loadable_image)
        projection, call = frame_observation(image, core, 'crc-writer')
        target, body = image.symbol(CRC_HELPER)
        facts.update(call=call, target=target, table=sha(image.read(image.address('_mk_crc64_byte'), 2048)))
        template = (HERE/'prepared_crc_machine.lean.inc').read_bytes()
        packet = run_checker('release/crc_schedule', ['machine'], [body, encoded(facts), template, image.data])
        result, source = packet.split(b'\n', 1)
        report = json.loads(result)
        for owner, name, expected in crc_read_sources(image, phase, projection)["modules"]:
            require((roots[owner]/(name+".lean")).read_text() == expected, "different CRC import "+name)
        bound = merge_imports(stage/'imports', dependencies)
        search = [stage, stage/'imports', LIB]
        validated_imports(frame, paths=search)
        for name, stem in (('PreparedCrcReturn', 'prepared_crc_return'),
                           ('CrcReadObservations', 'crc_read_observations'), ('CrcFullRead', 'crc_full_read')):
            compile_module(stage, name, (HERE/(stem+'.lean.inc')).read_text(), search)
        endpoint, filename = 'PreparedCrcMachine', 'prepared-crc-machine.json'
        compile_module(stage, endpoint, source.decode(), search)
    compiled = closure([stage/(endpoint+'.olean')], search, artifact_roots=search)
    crc_imports(phase, bound, compiled)
    if phase == 'machine':
        report['changed_object_control'] = stale_archive_control(stage, search)
    report.update(proof_directory=stage.name, compiled_modules=compiled)
    for directory in (stage, out):
        write_json(directory/filename, report)
    return report


def run_crc(phase, argv):
    if phase == 'machine':
        parser = argparse.ArgumentParser(prog='prepared_crc_machine.sh',
                                         description='Replay the prepared encoder and its physical CRC imports.')
        names = ('inputs', 'prepared', 'assignment', 'caller', 'entry', 'lane', 'wide', 'suffix', 'frame', 'out')
        parser.add_argument('--loadable-image', type=Path, help='recheck projections on the UUID-enabled image')
        labels = {}
    elif phase == 'caller':
        parser = argparse.ArgumentParser(prog='prepared_crc_call.sh',
                                         description='Bind the prepared Text CRC argument registers.')
        names = ('inputs', 'prepared', 'frame', 'out')
        labels = {'prepared': 'prepared_file', 'frame': 'frame_file'}
    else:
        parser = argparse.ArgumentParser(prog=f'crc_read_{phase}.sh', description='Replay a CRC read proof stage.')
        stages = {'schedule': (), 'lane_tail': ('prior',), 'wide': ('prior',),
                  'entry': ('schedule', 'prior'), 'suffix': ('prior', 'entry')}
        names = ('image', 'frame', *stages[phase], 'out')
        labels = {'prior': {'lane_tail':'schedule', 'wide':'tail'}.get(phase, 'lane')}
    for name in names:
        parser.add_argument(name, type=Path, metavar=labels.get(name, name))
    args = parser.parse_args(argv)
    if phase in ('machine', 'caller'):
        return crc_writer(phase, **vars(args))
    return crc_reader(phase, **vars(args))


def observe_reader(frame, imagefile, work):
    """Expose independent interpreter projections for the physical reader checker."""
    from core_binding import encoded, run_checker
    from macho import words
    from release import header_contract as header
    from release.acyclic_progress import linked_environment

    inputs = frame / 'inputs'
    image, core, entries, identity = bind_inputs(imagefile, *(inputs / k for k in ('core', 'artifact', 'ofuda', 'definitions')))
    signed = bind_source(image, *((inputs / k).read_bytes() for k in ('core', 'artifact', 'ofuda', 'source-replay.jsonl')))
    fn, = (fn for fn in core['fns'] if fn['name'] == {'module': 'frame', 'name': 'open_frame'})
    observed, paths = frame_observation(image, core, 'open-result')
    registers, call = frame_observation(image, core, 'crc-reader')
    projections = dict(FrameOpenObserved=observed, FrameOpenCalls=frame_observation(image, core, 'open-calls'),
                       HeaderObserved=header.native_module(image, core)[0],
                       HeaderContracts=header.public_contracts(core, entries),
                       OpenRegisters=registers, openPost=header.postcondition(core, fn, 'openPost'))
    for name, text in projections.items():
        (work / name).write_text(text)
    raw = b''.join(image._function_bytes(pc) for pc in image.starts)
    require(raw == image.read(image.text.addr, image.text.size), 'different linked text')
    (work / 'declarations').write_bytes(run_checker('release/progress_audit', ['transitive'],
                                                   [encoded(linked_environment(image)), raw]))
    helper, body = image.symbol('_mk_crc64_xz_copy')
    (work / 'helper').write_bytes(body)
    headers = {key: [entries[key][1], words(entries[key][2])]
               for key in ('inspect_header', 'inspect_header_bounded', 'read_word')}
    write_json(work / 'observations', dict(identity=identity, signed=signed, native=paths, headers=headers,
               helper=helper, call=call, stack_bytes=frame_observation(image, core, 'open-stack'),
               mutation_controls={k: frame_observation(image, core, f+'-controls')
                                  for k, f in [('caller', 'reader'), ('result', 'comparison')]}))


def replay_reader(rollup, work, stage):
    """Feed the native plan to the shared Lean resolver, SAT replay and compiler."""
    from release.acyclic_progress import compile_module
    from release.header_writer import sat_module

    full, crc = archived(rollup)
    paths = [crc, crc / 'imports', LIB]
    modules = checked_generation(full, crc, paths, ['PreparedCrcMachine'])
    plan = json.loads((work / 'plan').read_bytes())
    files, assertions = plan['files'], plan['assertions']
    root = stage / 'imports'
    readers = [({name: row['identity']}, [Path(row['folder'])]) for name, row in files.items()]
    bound = merge_imports(root, [(modules, paths), *readers])
    for name in assertions:
        dst = stage / 'assertions' / name
        dst.mkdir(parents=True)
        for filename in ('problem.cnf', 'refutation.lrat'):
            shutil.copyfile(Path(files[name]['folder']) / filename, dst / filename)
    def rebuild(name):
        recompile(name, root, stage, files[name]['identity'], assertions.get(name))
        print('Replayed', name, flush=True)
    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(rebuild, sorted(files)))
    shutil.rmtree(stage / 'rebuild')
    sat = sat_module(stage / 'registers', 'OpenRegisters', (work / 'OpenRegisters').read_text(), [root])
    paths = [stage, stage / 'registers', root]
    compile_module(stage, 'OpenPhysical', (HERE / 'frame_open_physical.lean.inc').read_text(), paths)
    closure_map = closure([stage / 'OpenPhysical.olean'], paths, artifact_roots=paths)
    write_json(work / 'resolved', dict(bound=bound, sat=sat, modules=closure_map))


def main():
    argv = sys.argv[1:]
    if argv[:1] in (['--reader-observations'], ['--reader-replay']):
        driver = observe_reader if argv[0] == '--reader-observations' else replay_reader
        driver(*(Path(p).resolve() for p in argv[1:]))
        return

    if argv[:1] == ["--crc"]:
        print(run_crc(argv[1], argv[2:])["theorem"])
        return
    if argv[:1] == ['--frame']:
        parser = argparse.ArgumentParser(prog='prepared_frame.sh',
                                         description='Join the three public calls with the signed frame.')
        names = ('public', 'text', 'start', 'seal', 'prepared', 'imports', 'out')
        driver = prepared_frame
    elif argv[:1] == ['--assign']:
        parser = argparse.ArgumentParser(prog='prepared_assign.sh',
                                         description='Join UTF-8 assignment with the signed frame.')
        names = ('assignment', 'prepared', 'imports', 'out')
        driver = prepared_assign
    else:
        parser = argparse.ArgumentParser(description=__doc__)
        names = ('frame_file', 'prepared', 'out')
        driver = run
    for name in names:
        parser.add_argument(name, type=Path)
    args = parser.parse_args(argv if driver is run else argv[1:])
    files = [getattr(args, name).resolve() for name in names]
    result = driver(*files)
    if driver is run:
        print(len(result['compiled_modules']), 'compiled modules,', len(result['assertions']),
              'independently replayed SAT assertions')
    else:
        print(result['theorem'])


if __name__ == '__main__':
    main()
