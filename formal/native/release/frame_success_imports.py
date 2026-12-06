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
from core_lrat import replay
from flow import PIN, words
from macho import require
from norito import sha, write_json
from release.composition_source import bind_source
from release.frame_success import actions, admission, parts_source
from release.header_contract import inputs as bind_inputs
from release.module_identity import assert_objects, closure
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
    from crc64_machine import loops, reductions
    from release import frame_primitives, link_slot_memory_crc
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
    projections,_ = frame_primitives.native_text(image,core)
    primitive = (HERE/'frame_primitives.lean.inc').read_text().replace('NATIVE_PROJECTIONS',projections)
    _, data = image.symbol('_mk_crc64_xz_copy')
    first = next(b for b in loops(data) if b.copy)
    finish = next(r for r in reductions(data) if r.first>first.end and r.kind=='barrett')
    vector,_,_ = link_slot_memory_crc.vector_proof(words(data),first.first,finish.first+len(finish.words))
    generated = {
        'FramePrimitiveProjection':primitive.split('NATIVE_GOALS')[0]+'\nend Norito.Release.FramePrimitives\n',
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
        flags.append('-Dsat.solver='+str(HERE.parent/'core_lrat.py'))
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
    from release.module_identity import stale_archive_control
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


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    for arg in ('frame','prepared','out'):
        parser.add_argument(arg,type=Path)
    a=parser.parse_args()
    result=run(a.frame.resolve(),a.prepared.resolve(),a.out.resolve())
    print(len(result['compiled_modules']),'compiled modules,',len(result['assertions']),'independently replayed SAT assertions')
