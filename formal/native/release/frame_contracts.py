"""Replay public frame source-to-native theorems on a reproduced release build or completed release report."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from macho import Image, require
from norito import signed_clauses, PACKAGE, ROOT, digest, parse_source_verification, sha, write_json
from core_binding import crc64_memory
from release import header_contract, header_writer, link_slot_memory


def unite_audits(frame, crc, out):
    # Lean selects one directory per module namespace. Put both independently
    # generated audit branches in the same search root.
    package = out/'audit/Norito'
    package.mkdir(parents=True,exist_ok=True)
    for root,names in [(frame/'primitives',('Crc64Contract',)),
                       (crc/'machine',('Crc64Machine','Crc64Residual','Crc64Schedule'))]:
        for name in names:
            filename=name+'.olean'
            shutil.copyfile(root/'audit/Norito'/filename,package/filename)


def writer_crc(frame, crc, out, caller=None):
    from core_binding import encoded, run_checker
    from release.acyclic_progress import compile_module
    from release.header_writer import PIN, missing_call_controls

    frame, crc, out = (path.resolve() for path in (frame, crc, out))
    if caller is None:
        metadata = json.loads((frame/'frame-contracts.json').read_bytes())
        if 'proof_directory' in metadata:
            directory = metadata['proof_directory']
            require(Path(directory).name == directory and directory.startswith('proofs-'), 'invalid frame proof directory')
            frame = frame/directory
        caller = json.loads((frame/'frame-contracts.json').read_bytes())
    public = (frame/'success/frame-success.json').read_bytes()
    receipt = (crc/'crc64-copy-result.json').read_bytes()
    checked = json.loads(receipt)
    binary, core, _, ids = header_contract.inputs(
        *(frame/'inputs'/name for name in ('image', 'core', 'artifact', 'ofuda', 'definitions')))
    address, code = binary.symbol('_mk_crc64_xz_copy')
    artifacts = {}
    for name in checked['modules']:
        require(name.isidentifier(), 'invalid native CRC module name')
        artifacts[name] = [sha((crc/(name+suffix)).read_bytes()) for suffix in ('.lean', '.olean')]
    facts = dict(ids=ids, frame=caller, public=json.loads(public), crc=checked, artifacts=artifacts,
                 success_sha256=sha(public), address=address, bytes=len(code),
                 machine=sha((crc/'machine/Crc64Image.olean').read_bytes()))
    frame_meta, result = json.loads(run_checker('release/frame_checks', ['caller'], [
        encoded(facts), (crc/'CrcCopyResult.lean').read_bytes(), (HERE/'crc64_memory_result.lean.inc').read_bytes()]))
    out.mkdir(parents=True,exist_ok=True)
    unite_audits(frame,crc,out)
    writer, success = frame/'writers', frame/'success'
    paths = [out, success, *(success/name for name in ('seal_frame-actions','seal_frame-domain','write_frame-actions','write_frame-domain')),
             frame/'word', frame/'word/native', writer, *(writer/name for name in
             ('Plain','Padded','word','bits','seal_frame','write_frame','physical/Plain','physical/Padded')),
             frame/'header', frame/'primitives', frame/'primitives/offset', frame/'primitives/crc',
             crc, crc/'machine', crc.parent/'direct-qualified', PIN/'.lake/build/lib/lean']
    write_json(out/'frame-caller.json',frame_meta)
    modules = {}
    for name, suffix in [('FrameSuccessLink','link'),('FrameSuccessPhysical','physical'),('FrameSuccessCalls','calls'),('FrameSuccessCrc','crc')]:
        source = (HERE/f'frame_success_{suffix}.lean.inc').read_text()
        modules[name] = compile_module(out,name,source,paths)
    modules['FrameOpenChecksum'] = compile_module(out,'FrameOpenChecksum',(HERE/'frame_open_crc.lean.inc').read_text(),paths)
    controls={mode:missing_call_controls(binary,core,mode) for mode in ('seal_frame','write_frame')}
    result.update(missing_call_controls=controls, image_sha256=ids['image_sha256'], core=ids['core'],
                  ofuda=ids['ofuda'], dependencies=dict(frame=sha((out/'frame-caller.json').read_bytes()),
                                                       public_writers=sha(public), native_crc=sha(receipt)),
                  modules=modules, module_sha256={name:sha((out/(name+'.olean')).read_bytes()) for name in modules})
    write_json(out/'frame-success-crc.json', result)
    return result


def reader_source(frame, out, caller=None):
    from release.acyclic_progress import compile_module
    from core_binding import frame_observation
    from release.header_contract import inputs, postcondition
    from release.header_writer import PIN, render, sat_module

    frame,out=(p.resolve() for p in (frame,out))
    if caller is None:
        caller=json.loads((frame/'frame-contracts.json').read_bytes())
        if 'proof_directory' in caller:
            name=caller['proof_directory']
            require(Path(name).name==name and name.startswith('proofs-'),'invalid frame archive directory')
            frame=frame/name
    binary,core,_,ids=inputs(*(frame/'inputs'/key for key in ('image','core','artifact','ofuda','definitions')))
    linked=frame/'native-frame';crc=frame/'native/crc-copy'
    writerReceipt=(linked/'frame-success-crc.json').read_bytes()
    writers=json.loads(writerReceipt)
    receipt = json.loads(render('open-inputs', dict(
        prior=caller, frame=writers, ids=dict(ids, native_frame=sha(writerReceipt)))))
    for name in ('FrameSuccessCrc','FrameOpenChecksum'):
        require(sha((linked/(name+'.olean')).read_bytes())==writers['module_sha256'][name],
                'changed checked CRC caller module')
    out.mkdir(parents=True,exist_ok=True)
    unite_audits(frame,crc,out)
    shutil.copyfile(PIN/'.lake/build/lib/lean/audit/Norito/FramePadding.olean',out/'audit/Norito/FramePadding.olean')
    w=frame/'writers';s=frame/'success'
    paths=[out,out/'observed',out/'calls',linked,crc,crc/'machine',crc.parent/'direct-qualified',s,
           *(s/n for n in ('write_frame-actions','seal_frame-actions','seal_frame-domain','write_frame-domain')),
           frame/'word',frame/'word/native',w,*(w/n for n in ('Plain','Padded','word','bits','seal_frame','write_frame',
           'physical/Plain','physical/Padded')),frame/'header',frame/'header/header',frame/'header/bounds',
           frame/'primitives',frame/'primitives/offset',frame/'primitives/crc',PIN/'.lake/build/lib/lean']
    code,inventory=frame_observation(binary,core,'open-result')
    modules={'FrameOpenObserved':sat_module(out/'observed','FrameOpenObserved',code,paths)}
    modules['FrameOpenCalls']=sat_module(out/'calls','FrameOpenCalls',frame_observation(binary,core,'open-calls'),paths)
    fn=next(f for f in core['fns'] if f['name']=={'module':'frame','name':'open_frame'})
    post=postcondition(core,fn,'openPost')
    for name,kind in [('FrameOpenSource','source'),('FrameOpenLink','link'),('FrameOpenMemory','memory')]:
        text=(HERE/f'frame_open_{kind}.lean.inc').read_text().replace('SIGNED_POST',post)
        modules[name]={'source':compile_module(out,name,text,paths)}
    receipt.update(open_post_sha256=sha(post.encode()), native=inventory, modules=modules,
                   mutations=frame_observation(binary, core, 'comparison-controls'))
    write_json(out/'open-frame-source.json', receipt)
    return receipt


def writer_success(inputs, header, primitives, writers, word, out):
    """Run the two caller proofs and replay their public Some postconditions."""
    from concurrent.futures import ThreadPoolExecutor

    inputs, header, primitives, writers, word, out = (p.resolve() for p in (inputs, header, primitives, writers, word, out))
    out.mkdir(parents=True, exist_ok=True)
    image, core, _, ids = header_contract.inputs(*(inputs / p for p in ("image", "core", "artifact", "ofuda", "definitions")))
    dependencies = {"header": header / "header-source.json", "word": word / "frame-word.json",
                    "primitives": primitives / "frame-primitives.json", "writer": writers / "header-writer.json"}
    raw = {name: path.read_bytes() for name, path in dependencies.items()}
    observed = {name: json.loads(data) for name, data in raw.items()}
    report = json.loads(header_writer.render("success-inputs", dict(observed, ids=ids)))
    paths = [out, word, word / "native", writers, *(writers / name for name in
             ("Plain", "Padded", "word", "bits", "seal_frame", "write_frame", "physical/Plain", "physical/Padded")),
             header, primitives, primitives / "offset", primitives / "crc", header_writer.PIN / ".lake/build/lib/lean"]
    modules = {}

    def lean(name, source):
        modules[name] = {"source": header_writer.compile_module(out, name, source, paths)}

    def both(mode):
        proofs = []
        for label, (name, code) in [("actions", header_writer.actions(image, core, mode)),
                                    ("domain", header_writer.admission(mode))]:
            directory = out / (mode + "-" + label)
            proofs.append((name, directory, header_writer.sat_module(directory, name, code, paths)))
        return proofs

    clauses = signed_clauses(core, "public")
    lean("FrameSuccessParts", header_writer.parts_source())
    lean("FrameSuccessClauses", (HERE / "frame_success_clauses.lean.inc").read_text().replace("SIGNED_SOME", clauses))
    with ThreadPoolExecutor(max_workers=2) as pool:
        for group in pool.map(both, ("seal_frame", "write_frame")):
            for name, directory, info in group:
                paths.append(directory)
                modules[name] = info
    for suffix in ("Memory", "Link", "Physical"):
        lean("FrameSuccess" + suffix, (HERE / f"frame_success_{suffix.lower()}.lean.inc").read_text())
    controls = {mode: header_writer.missing_call_controls(image, core, mode) for mode in ("write_frame", "seal_frame")}
    report.update(missing_call_controls=controls, image_sha256=ids["image_sha256"], core=ids["core"], ofuda=ids["ofuda"],
                  definitions_sha256=ids["source_sha256"], dependencies={k: sha(b) for k, b in raw.items()},
                  modules=modules, generated_some_clauses_sha256=sha(clauses.encode()))
    write_json(out / "frame-success.json", report)
    return report


def release_inputs(location):
    if location.is_dir() and (location/'build/build.json').is_file():
        return location
    path = location/'release.json' if location.is_dir() else location
    report=json.loads(path.read_bytes()); directory=report['proof_directory']
    require(Path(directory).name == directory and directory.startswith('proofs-'),'invalid release proof directory')
    archive=path.parent/directory
    require(report['build'] == json.loads((archive/'build/build.json').read_bytes()), 'release build inputs changed')
    return archive


def attach_crc(stage, caller, cached=None):
    direct = stage/'native'/'direct-qualified'
    checksum = stage/'native'/'crc-copy'
    if cached is None:
        link_slot_memory.compile_model(direct)
        crc64_memory(stage/'inputs/image',direct,checksum)
    else:
        shutil.copytree(cached,checksum)
        direct.mkdir(parents=True)
        for name in ('Flow','GuardModel','LinkRegister','LinkSlotMemory'):
            for ext in ('.lean','.olean'):
                filename = name+ext
                shutil.copyfile(cached.parent/'direct-qualified'/filename,direct/filename)
    native = writer_crc(stage,checksum,stage/'native-frame',caller=caller)
    out = dict(caller)
    out['entries'] = caller['entries'] | native['entries']
    out['public_writer_results'] = {
        name:[*results[:-1],native['entries'][name]] for name,results in caller['public_writer_results'].items()}
    out['public_writer_crc_boundary'] = native['domain']
    out['reader_checksum'] = native['reader_checksum']
    out['receipts'] = caller['receipts'] | {'native_frame':sha((stage/'native-frame/frame-success-crc.json').read_bytes()),
                                            'native_crc':sha((checksum/'crc64-copy-result.json').read_bytes())}
    return out


def with_reader(caller, reader_receipt):
    opened=json.loads(reader_receipt)
    require(all(caller[key]==opened[key] for key in ('core','ofuda','image_sha256')) and
            opened['crc_caller_sha256']==caller['receipts']['native_frame'] and
            opened['signed_headers_sha256']==caller['receipts']['headers'],
            'signed reader proof does not belong to the frame release')
    return caller | {'entries':caller['entries'] | {opened['entry']:opened['theorem']},
                     'receipts':caller['receipts'] | {'opened':sha(reader_receipt)}}


def check(stage, released, replay, kamotsu, package, crc_proof=None, review_flags=()):
    paths = release_inputs(released.resolve())
    files = {'image':'build/library.dylib','core':'build/library.core.json', 'artifact':'source/norito.core',
             'ofuda':'source/norito.ofuda','definitions':'PackageDefs.lean','build':'build/build.json'}
    inputs=stage/'inputs';inputs.mkdir(parents=True)
    for key, name in files.items():
        shutil.copyfile(paths/name,inputs/key)
    build=json.loads((inputs/'build').read_bytes())
    require(build['image_sha256']==sha((inputs/'image').read_bytes()) and build['canonical_core']==digest('core',(inputs/'artifact').read_bytes()) and
            build['source_certificate']==digest('ofuda',(inputs/'ofuda').read_bytes()), 'release receipt identifies different frame inputs')
    log=inputs/'source-replay.jsonl'
    if replay:
        shutil.copyfile(replay,log)
    else:
        old=paths/'source-replay.log'
        if not review_flags and old.is_file() and old.read_bytes().lstrip().startswith(b'{'):
            shutil.copyfile(old,log)
        else:
            with log.open('wb') as output:
                subprocess.run([kamotsu,'--message-format','json','--package',package,'verify',paths/files['ofuda'],paths/files['artifact'],*review_flags],
                               cwd=ROOT,stdout=output,check=True)
    im,core,art,cert,defs=(inputs/key for key in ('image','core','artifact','ofuda','definitions'))
    header=header_contract.run(im,core,art,cert,defs,stage/'header',log)
    image=Image(im); program=json.loads(core.read_bytes())
    primitives=header_writer.primitives(image,program,stage/'primitives',stage/'header')
    writers=header_writer.run(inputs,stage/'header',stage/'primitives',stage/'writers')
    word=header_writer.word_proofs(inputs,stage/'header',stage/'writers',stage/'word')
    success=writer_success(inputs,stage/'header',stage/'primitives',stage/'writers',stage/'word',stage/'success')
    header_contract.linked_range(image,program,stage/'range')
    crc=header_contract.range_source(im,core,defs,stage/'range',stage/'range-source')
    require(primitives['image_sha256']==crc['image_sha256']==header['image_sha256']==build['image_sha256'] and
            crc['core_sha256']==header['core_sha256'] and crc['source_defs_sha256']==primitives['definitions_sha256']==header['source_sha256'],
            'frame source proofs refer to different inputs')
    report=dict(source=header['source'],image_sha256=build['image_sha256'],compiler_sha256=build['compiler_sha256'],
                definitions=header['definitions'],core=build['canonical_core'],ofuda=build['source_certificate'],
                private_writer=writers['private_writer'],private_word=word['theorem'],public_writer_results={name:[*results,success['entries'][name]] for name,results in writers['public_writers'].items()},
                public_writer_crc_boundary=success['crc_boundary'],
                entries={'frame::inspect_header':header['theorems'][3],'frame::inspect_header_bounded':header['theorems'][0],
                         'frame::extend_crc_range':crc['theorem'],'frame::payload_start':primitives['theorems'][0],
                         'frame::extend_crc':primitives['theorems'][1]},
                receipts={name:sha((stage/path).read_bytes()) for name,path in [
                    ('success','success/frame-success.json'),('word','word/frame-word.json'),('writers','writers/header-writer.json'),('headers','header/header-source.json'),('primitives','primitives/frame-primitives.json'),('crc_range','range-source/source-bridge.json')]})
    report=attach_crc(stage,report,crc_proof)
    reader_source(stage,stage/'frame-reader',caller=report)
    report=with_reader(report,(stage/'frame-reader/open-frame-source.json').read_bytes())
    write_json(stage/'frame-contracts.json',report)
    return report


if __name__ == '__main__' and sys.argv[1:2] == ['--writer-crc']:
    cli = argparse.ArgumentParser(prog='frame_success_crc.sh', description='Replay the public writer CRC return.')
    cli.add_argument('frame', type=Path, help='completed frame-contracts directory')
    cli.add_argument('crc', type=Path, help='completed native crc64-copy-result directory')
    cli.add_argument('out', type=Path)
    result = writer_crc(**vars(cli.parse_args(sys.argv[2:])))
    print(f"Checked both signed frame writer successes with the CRC return and byte transfers in {result['image_sha256']}.")
    sys.exit(0)


if __name__ == '__main__' and sys.argv[1:2] == ['--reader']:
    cli = argparse.ArgumentParser(prog='frame_open_source.sh', description='Replay the signed open_frame proof.')
    cli.add_argument('frame', type=Path, help='signed frame-contracts release with native CRC caller proof')
    cli.add_argument('out', type=Path)
    print(reader_source(**vars(cli.parse_args(sys.argv[2:])))['theorem'])
    sys.exit(0)


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('release',type=Path,help='release.json, its parent directory, or the reproduced release proof directory')
    cli.add_argument('out',type=Path)
    cli.add_argument('--source-replay',type=Path,help='accepted Kamotsu JSON replay of this exact release')
    cli.add_argument('--crc-proof',type=Path,help='reuse a completed CRC64 memory proof for the same image')
    cli.add_argument('--kamotsu',type=Path,default=ROOT/'target/release/kamotsu')
    cli.add_argument('--package',type=Path,default=PACKAGE)
    args=parse_source_verification(cli);out=args.out.resolve();out.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryDirectory(dir=out,prefix='.checking-') as tmp:
        stage=Path(tmp)/'proofs'
        report=check(stage,args.release,args.source_replay,args.kamotsu,args.package,args.crc_proof,args.review_flags)
        archive=Path(tempfile.mkdtemp(dir=out,prefix='proofs-'))
        stage.replace(archive)
        write_json(out/'frame-contracts.json',report|{'proof_directory':archive.name})
    print(f'Checked {len(report["entries"])} signed public frame results, both public writer outcomes and both private frame writers against the reproduced native code.')
