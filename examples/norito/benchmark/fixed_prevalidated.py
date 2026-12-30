#!/usr/bin/env python3
"""Time a rebuilt or archived fixed-schema adapter against the independent Makoto encoder."""
import argparse
import csv
import hashlib
import json
import math
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
sys.path.insert(0,str(HERE.parent/'conformance'))
from fixed_prevalidated_diff import compare_effects
from public_string_abi import ENTRIES, entry_indices
from public_prevalidated import SEED, build_driver, summarize_processes, timing_reference
from typed import build_adapter

SIZES = (0,8,32,118,119,120,127,128,256,1024,4096,16384,65535)


def sha(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream,'sha256').hexdigest()


def write_json(path,data):
    path.write_text(json.dumps(data,sort_keys=True,indent=2,allow_nan=False)+'\n')


def validate_rows(paths, pairs, reference=None):
    """Require every original measurement, count and pair order before interpreting the medians."""
    for process,path in enumerate(paths):
        with path.open(newline='') as stream:
            reader = csv.DictReader(stream)
            variant = timing_reference(reader.fieldnames or ())
            if reference is not None and variant != reference:
                raise ValueError('mixed timing references')
            reference = variant
            rows = list(reader)
        expected = {(n,corpus,pair) for n in SIZES for corpus in ('ASCII','multilingual') for pair in range(pairs)}
        for row in rows:
            n,pair = int(row['bytes']),int(row['pair'])
            key = n,row['corpus'],pair
            length = 40+max(1,(n.bit_length()+6)//7)+n
            if key not in expected or int(row['process']) != process:
                raise ValueError('duplicate, extra or misattributed timing sample in '+path.name)
            expected.remove(key)
            if (row[reference+'_first'] != str((pair+process)%2==0).lower() or int(row['frame_length']) != length or
                    int(row['output_capacity'])<length or int(row['operations'])!=max(512,min(250000,32*1024*1024//length))):
                raise ValueError('wrong frame extent, order or work count in '+path.name)
            for codec in (reference,'makoto'):
                for clock in ('cpu','wall'):
                    value = float(row[f'{codec}_{clock}_ns'])
                    if not math.isfinite(value) or value<=0:
                        raise ValueError('invalid raw time in '+path.name)
        if expected:
            raise ValueError('missing raw timing samples in '+path.name)


def summarize(paths,pairs,reference=None):
    validate_rows(paths,pairs,reference)
    cases = summarize_processes(paths,reference)
    records = {}
    for clock in ('cpu','wall'):
        ratios = [case[clock]['paired_speedup'] for case in cases.values()]
        records[clock] = dict(cases=len(ratios),median_wins=sum(x>1 for x in ratios),
                              median_ties=sum(x==1 for x in ratios),median_losses=sum(x<1 for x in ratios),
                              minimum=min(ratios),maximum=max(ratios),
                              pair_wins=sum(case[clock]['pair_wins'] for case in cases.values()),
                              pair_ties=sum(case[clock]['pair_ties'] for case in cases.values()),
                              pair_losses=sum(case[clock]['pair_losses'] for case in cases.values()))
    return dict(processes=len(paths),pairs_per_process=pairs,files={p.name:sha(p) for p in paths},clocks=records,cases=cases)


def import_three_call(report_file,reference,public_image,stage,*,public_build=None,sanitized=False):
    raw = report_file.read_bytes()
    report = json.loads(raw)
    identity = report.get('build', report)
    current = reference.get('kind') == 'makoto'
    key = 'makoto_reference' if current else 'rust_reference'
    other = 'rust_reference' if current else 'makoto_reference'
    if identity.get(key)!=reference or other in identity or identity['image_sha256']!=sha(public_image):
        raise ValueError('different three-call reference or public image')
    if current and (report.get('sanitized') is not sanitized or
                    report.get('native_build_receipt_sha256') != public_build):
        raise ValueError('different three-call instrumentation or public build')
    dest = stage/'three-call'
    dest.mkdir()
    (dest/'original-report.json').write_bytes(raw)
    paths = []
    for i,record in enumerate(report['samples']):
        name = f'process-{i}.csv'
        source_name = record['filename']
        digest = record['sha256']
        if len(digest)!=64 or any(c not in '0123456789abcdef' for c in digest):
            raise ValueError('invalid three-call source digest')
        if source_name not in (name, f'process-{i}-{digest}.csv'):
            raise ValueError('invalid three-call source filename')
        file = report_file.parent/source_name
        copied = Path(shutil.copyfile(file,dest/name))
        if sha(copied)!=digest:
            raise ValueError('changed three-call source measurement')
        paths.append(copied)
    if len(paths)!=report['processes']:
        raise ValueError('incomplete three-call process set')
    return summarize(paths,report['pairs_per_process'],'reference' if current else 'rust')


def load_adapter(a, adapter):
    """A fresh proof-gated build and replay of a frozen library have distinct provenance."""
    image = adapter/'libnorito_qualified.dylib'
    if a.prepared_proof:
        evidence = json.loads(a.prepared_proof.read_bytes())
        name = evidence.get('proof_directory','.')
        if name != '.' and (not name.startswith('proofs-') or Path(name).name != name):
            raise ValueError('invalid prepared proof directory')
        archive = a.prepared_proof.parent/name
        if json.loads((archive/a.prepared_proof.name).read_bytes()) != evidence:
            raise ValueError('prepared proof differs from its archive')
        if evidence['image_sha256'] != a.image_sha256:
            raise ValueError('different archived adapter identity')
        shutil.copyfile(archive/'libnorito_onecall.dylib', image)
        shutil.copyfile(archive/'consumer'/'benchmark.core.json', adapter/'benchmark.core.json')
        compiler = evidence['compiler_sha256']
    else:
        compiler = sha(a.makotoc)
        build_adapter(adapter,a.makotoc,release=True,norito=a.norito)
        if sha(a.makotoc) != compiler:
            raise ValueError('package compiler changed during build')
        subprocess.run(['cc','-dynamiclib','-Wl,-no_fixup_chains','-Wl,-install_name,@rpath/libnorito_onecall.dylib',
                        '-o',image,adapter/'bridge.o'],check=True)
    if sha(image) != a.image_sha256:
        raise ValueError('different adapter image '+sha(image))
    return image, compiler


def run(a):
    if sys.platform!='darwin' or platform.machine()!='arm64':
        raise ValueError('these two shared-library ABIs require Darwin ARM64')
    if a.processes<1 or a.pairs<1:
        raise ValueError('positive process and pair counts required')
    reference_bytes = a.reference.read_bytes()
    pinned = json.loads(reference_bytes)['benchmark_program']
    core_bytes = a.public_core.read_bytes()
    build_bytes = a.public_build.read_bytes()
    public_build = json.loads(build_bytes)
    ids = entry_indices(core_bytes,public_build)
    if public_build['canonical_core'] != pinned['library_core']:
        raise ValueError('different public library Core')
    a.out.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryDirectory(dir=a.out,prefix='.checking-') as temp:
        stage = Path(temp)/'benchmark'
        stage.mkdir()
        adapter = stage/'adapter'
        adapter.mkdir()
        image, compiler = load_adapter(a, adapter)
        encoded = (adapter/'benchmark.core.json').read_bytes().removesuffix(b'\n')
        program = 'sha256:'+hashlib.sha256(b'makoto.core.v1\0'+encoded).hexdigest()
        if program != pinned['benchmark_core']:
            raise ValueError('adapter source differs from the pinned benchmark Core')
        public = stage/'three-call.dylib'
        shutil.copyfile(a.public_image,public)
        if sha(public) != public_build['image_sha256']:
            raise ValueError('different public library image')
        (stage/'three-call.core.json').write_bytes(core_bytes)
        (stage/'three-call.build.json').write_bytes(build_bytes)
        (stage/'reference.json').write_bytes(reference_bytes)
        for name in ('prevalidated.mkt','fixed_prevalidated.py','fixed_prevalidated_diff.py',
                     'public_prevalidated.py','strict_scalar.py'):
            shutil.copyfile(HERE/name,stage/name)
        exe, reference = build_driver(stage, a.seed, check=a.check)
        three = import_three_call(a.three_call_receipt,reference,public,stage,
                                  public_build=sha(stage/'three-call.build.json'),sanitized=a.check)
        comparisons = compare_effects(image,public,dict(zip(ENTRIES,ids)),len(json.loads(core_bytes)['fns']))
        raw = stage/'one-call'
        raw.mkdir()
        paths = []
        for i in range(a.processes):
            path = raw/f'process-{i}.csv'
            with path.open('wb') as out:
                subprocess.run([exe,str(i),str(a.pairs),*map(str,SIZES)],cwd=stage,stdout=out,check=True)
            paths.append(path)
        if sha(image)!=a.image_sha256 or sha(public)!=public_build['image_sha256']:
            raise ValueError('image changed during benchmarking')
        one = summarize(paths,a.pairs,'reference')
        sources = [*sorted(stage.glob('*.py')),*sorted(stage.glob('*.mkt')),*sorted(stage.glob('*.c')),
                   *sorted(adapter.glob('*.c')),stage/'driver.input']
        report = dict(host=platform.platform(),fixed_schema_length=16,layout='Compact',alignment=8,
                      corpus_members=16,condition='Both Makoto writers use prevalidated owned text and write '
                      'complete frames into reused, equally sized buffers.',
                      comparison='CPU and elapsed values are paired within a route and process. The two routes were measured independently.',
                      adapter_image_sha256=sha(image),public_image_sha256=sha(public),benchmark_core=program,
                      compiler_sha256=compiler,public_build_sha256=sha(stage/'three-call.build.json'),
                      public_signed_source=public_build['source_certificate'],makoto_reference=reference,
                      sanitized=a.check, adapter_origin='archived' if a.prepared_proof else 'rebuilt',
                      reference_receipt_sha256=sha(stage/'reference.json'),
                      three_call_receipt_sha256=sha(stage/'three-call'/'original-report.json'),
                      benchmark_sha256=sha(exe),sources={p.name:sha(p) for p in sources},
                      differential=comparisons,one_call=one,three_call=three)
        archive = Path(tempfile.mkdtemp(dir=a.out,prefix='run-'))
        stage.replace(archive)
        report['directory']=archive.name
        write_json(archive/'fixed-prevalidated.json',report)
        # Publish only fully checked outputs. Keep each completed run reproducible.
        with tempfile.NamedTemporaryFile(dir=a.out,delete=False) as f:
            target = Path(f.name)
        write_json(target,report)
        target.replace(a.out/'fixed-prevalidated.json')
    return report


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    origin=parser.add_mutually_exclusive_group(required=True)
    origin.add_argument('--makotoc',type=Path,help='build and check the adapter using the matching package compiler')
    origin.add_argument('--prepared-proof',type=Path,help='use the existing library and Core from a prepared-library proof archive')
    parser.add_argument('--norito',type=Path)
    parser.add_argument('--seed',type=Path,default=SEED)
    parser.add_argument('--check',action='store_true',help='instrument the caller with ASan and UBSan')
    for name in ('public-image','public-core','public-build','reference','three-call-receipt','out'):
        parser.add_argument('--'+name,required=True,type=lambda x:Path(x).resolve())
    parser.add_argument('--image-sha256',required=True,help='pinned fixed-schema adapter image digest')
    parser.add_argument('--processes',type=int,default=5)
    parser.add_argument('--pairs',type=int,default=7)
    a=parser.parse_args()
    if bool(a.norito) != bool(a.makotoc):
        parser.error('supply --norito with --makotoc only')
    if a.makotoc:
        a.makotoc, a.norito = a.makotoc.resolve(), a.norito.resolve()
    result=run(a)
    print(json.dumps({k:result[k]['clocks'] for k in ('one_call','three_call')},indent=2))
