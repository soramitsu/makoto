"""Compose the native CRC run and the signed public frame writer on the same heap."""
import argparse
import json
import shutil
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from macho import require
from norito import sha, write_json
from release.acyclic_progress import compile_module
from release.frame_success import missing_call_controls
from release.header_contract import inputs as bind_inputs
from release.header_writer import PIN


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


def run(frame, crc, out, caller=None):
    frame, crc, out = (path.resolve() for path in (frame, crc, out))
    if caller is None:
        metadata = json.loads((frame/'frame-contracts.json').read_bytes())
        if 'proof_directory' in metadata:
            directory = metadata['proof_directory']
            require(Path(directory).name == directory and directory.startswith('proofs-'), 'invalid frame proof directory')
            frame = frame/directory
        caller = json.loads((frame/'frame-contracts.json').read_bytes())
    # The aggregate may include the checksum proof itself. Bind the signed
    # inputs and the lower-level caller receipts needed by this proof.
    frame_meta = {key:caller[key] for key in ('image_sha256','core','ofuda')}
    frame_meta['receipts'] = {key:caller['receipts'][key] for key in ('headers','primitives','writers','word','success')}
    public = (frame/'success/frame-success.json').read_bytes()
    crc_receipt = (crc/'crc64-copy-result.json').read_bytes()
    crc_meta = json.loads(crc_receipt)
    binary,core,_,ids=bind_inputs(*(frame/'inputs'/name for name in ('image','core','artifact','ofuda','definitions')))
    pub_meta=json.loads(public)
    image=ids['image_sha256']
    require(all(ids[key]==frame_meta[key]==pub_meta[key] for key in ('core','ofuda')) and
            pub_meta['definitions_sha256']==ids['source_sha256'],'frame caller must bind its exact signed release inputs')
    require(image == frame_meta['image_sha256'] == pub_meta['image_sha256'] == crc_meta['image_sha256'],
            'frame caller and checksum helper must bind the same release image')
    require(frame_meta['receipts']['success'] == sha(public), 'frame writer receipt changed')
    require((crc/'CrcCopyResult.lean').read_bytes() == (HERE/'crc64_memory_result.lean.inc').read_bytes(),
            'unexpected native CRC relation')
    address,words=binary.symbol('_mk_crc64_xz_copy')
    require(crc_meta['symbol']=='_mk_crc64_xz_copy' and crc_meta['address']==address and
            crc_meta['function_words']*4==len(words),'CRC proof bound another native symbol')
    required_modules = {'CrcCopyMemory','CrcCopyBytes','CrcScalarBytes','CrcAffine','CrcEdgeRegs',
                        'CrcLaneStep','CrcLaneImage','CrcLaneDecode','CrcCopyResult','CrcStoreMutants'}
    require(crc_meta['theorem']=='CrcCopyResult.returned' and set(crc_meta['modules'])==required_modules and
            set(crc_meta['module_sha256'])==required_modules, 'incomplete native CRC register or memory evidence')
    for mod, digest in crc_meta['modules'].items():
        require(mod.isidentifier() and sha((crc/(mod+'.lean')).read_bytes())==digest and
                sha((crc/(mod+'.olean')).read_bytes())==crc_meta['module_sha256'][mod],
                'changed native CRC proof module')
    require(sha((crc/'machine/Crc64Image.olean').read_bytes())==crc_meta['machine_sha256'],
            'changed image-specific PMULL proof')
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
    result = dict(missing_call_controls=controls,image_sha256=image,core=frame_meta['core'],ofuda=frame_meta['ofuda'],
                  dependencies={'frame':sha((out/'frame-caller.json').read_bytes()),'public_writers':sha(public),'native_crc':sha(crc_receipt)},
                  modules=modules,module_sha256={name:sha((out/(name+'.olean')).read_bytes()) for name in modules},
                  entries={'frame::seal_frame':'Norito.Release.FrameSuccess.sealNative',
                                           'frame::write_frame':'Norito.Release.FrameSuccess.copyNative'},
                  reader_checksum='Norito.Release.FrameOpen.rangeCheck',
                  domain='Valid Darwin caller slices and private stack, schema and payload bytes in the same physical memory, and a normally returning linked CRC execution for a positive payload.',
                  conclusion='The native result is Some with the signed length. Every caller-visible byte matches the signed output, including the checksum of the original payload, the requested copy, and the unchanged suffix.')
    write_json(out/'frame-success-crc.json',result)
    return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('frame',type=Path,help='completed frame-contracts directory')
    parser.add_argument('crc',type=Path,help='completed native crc64-copy-result directory')
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    result=run(args.frame,args.crc,args.output)
    print(f"Checked both signed frame writer successes with the CRC return and byte transfers in {result['image_sha256']}.")
