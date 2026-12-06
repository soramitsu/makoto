#!/usr/bin/env python3
"""Rebuild and time the fixed 16-byte schema shared-library adapter against pinned Rust Norito."""
import argparse
import csv
import hashlib
import json
import math
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'conformance'))
from fixed_prevalidated_diff import compare_effects
from public_string_abi import ENTRIES, entry_indices
from rust_reference import checkout_id, rust_sources
from typed import build_adapter

SIZES = (0,8,32,118,119,120,127,128,256,1024,4096,16384,65535)


def sha(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream,'sha256').hexdigest()


def write_json(path,data):
    path.write_text(json.dumps(data,sort_keys=True,indent=2,allow_nan=False)+'\n')


def validate_rows(paths, pairs):
    """Require every original measurement, count and pair order before interpreting the medians."""
    for process,path in enumerate(paths):
        with path.open(newline='') as stream:
            rows = list(csv.DictReader(stream))
        expected = {(n,corpus,pair) for n in SIZES for corpus in ('ASCII','multilingual') for pair in range(pairs)}
        for row in rows:
            n,pair = int(row['bytes']),int(row['pair'])
            key = n,row['corpus'],pair
            length = 40+max(1,(n.bit_length()+6)//7)+n
            if key not in expected or int(row['process']) != process:
                raise ValueError('duplicate, extra or misattributed timing sample in '+path.name)
            expected.remove(key)
            if (row['rust_first'] != str((pair+process)%2==0).lower() or int(row['frame_length']) != length or
                    int(row['output_capacity'])<length or int(row['operations'])!=max(512,min(250000,32*1024*1024//length))):
                raise ValueError('wrong frame extent, order or work count in '+path.name)
            for codec in ('rust','makoto'):
                for clock in ('cpu','wall'):
                    value = float(row[f'{codec}_{clock}_ns'])
                    if not math.isfinite(value) or value<=0:
                        raise ValueError('invalid raw time in '+path.name)
        if expected:
            raise ValueError('missing raw timing samples in '+path.name)


def summarize(paths,pairs):
    from public_prevalidated import summarize_processes
    validate_rows(paths,pairs)
    cases = summarize_processes(paths)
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


def import_three_call(report_file,reference,public_image,stage):
    report = json.loads(report_file.read_bytes())
    identity = report.get('build', report)
    if identity['rust_reference']!=reference or identity['image_sha256']!=sha(public_image):
        raise ValueError('different three-call Rust or Makoto identity')
    dest = stage/'three-call'
    dest.mkdir()
    shutil.copyfile(report_file,dest/'original-report.json')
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
        if sha(file)!=digest:
            raise ValueError('changed three-call source measurement')
        paths.append(Path(shutil.copyfile(file,dest/name)))
    if len(paths)!=report['processes']:
        raise ValueError('incomplete three-call process set')
    return summarize(paths,report['pairs_per_process'])


def run(a):
    if sys.platform!='darwin' or platform.machine()!='arm64':
        raise ValueError('these two shared-library ABIs require Darwin ARM64')
    if a.processes<1 or a.pairs<1:
        raise ValueError('positive process and pair counts required')
    pinned = json.loads(a.reference.read_bytes())
    reference = pinned['rust_reference']
    core_bytes = a.public_core.read_bytes()
    public_build = json.loads(a.public_build.read_bytes())
    ids = entry_indices(core_bytes,public_build)
    if sha(a.public_image)!=public_build['image_sha256'] or public_build['canonical_core']!=pinned['benchmark_program']['library_core']:
        raise ValueError('different public library image or signed program Core')
    def check_rust():
        rustc=subprocess.check_output(['rustc','--version'],cwd=a.iroha,text=True).strip()
        if (rustc!='rustc '+reference['rustc'] or sha(a.rlib)!=reference['rlib_sha256'] or
                checkout_id(a.iroha)!=reference['iroha_revision'] or rust_sources(a.iroha)!=reference['crates_norito_sha256']):
            raise ValueError('unmatched Rust compiler, crate source, checkout or rlib')
    check_rust()
    a.out.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryDirectory(dir=a.out,prefix='.checking-') as temp:
        stage = Path(temp)/'benchmark'
        stage.mkdir()
        adapter = stage/'adapter'
        adapter.mkdir()
        build_adapter(adapter,a.makotoc,release=True,norito=a.norito)
        encoded = (adapter/'benchmark.core.json').read_bytes().removesuffix(b'\n')
        program = 'sha256:'+hashlib.sha256(b'makoto.core.v1\0'+encoded).hexdigest()
        if program!=pinned['benchmark_program']['benchmark_core']:
            raise ValueError('adapter source differs from the pinned benchmark Core')
        image = adapter/'libnorito_qualified.dylib'
        subprocess.run(['cc','-dynamiclib','-Wl,-no_fixup_chains','-Wl,-install_name,@rpath/libnorito_onecall.dylib',
                        '-o',image,adapter/'bridge.o'],check=True)
        if sha(image)!=a.image_sha256:
            raise ValueError('different rebuilt adapter image '+sha(image))
        shutil.copyfile(a.public_image,stage/'three-call.dylib')
        shutil.copyfile(a.public_core,stage/'three-call.core.json')
        shutil.copyfile(a.public_build,stage/'three-call.build.json')
        shutil.copyfile(a.reference,stage/'reference.json')
        comparisons=compare_effects(image,stage/'three-call.dylib',dict(zip(ENTRIES,ids)),len(json.loads(core_bytes)['fns']))
        for name in ('fixed_prevalidated.rs','fixed_prevalidated.py','fixed_prevalidated_diff.py','public_prevalidated.py','clock.c'):
            shutil.copyfile(HERE/name,stage/name)
        exe = stage/'fixed-prevalidated'
        clock = stage/'clock.o'
        deps = a.rlib.parent
        if deps.name!='deps':
            deps /= 'deps'
        subprocess.run(['cc','-O2','-c',stage/'clock.c','-o',clock],check=True)
        subprocess.run(['rustc','--edition=2024','-C','opt-level=3','-C','target-cpu=native',stage/'fixed_prevalidated.rs',
                        '--extern','norito='+str(a.rlib),'-L','dependency='+str(deps),'-C','link-arg='+str(clock),'-o',exe],
                        cwd=a.iroha,check=True)
        raw = stage/'one-call'
        raw.mkdir()
        paths = []
        for i in range(a.processes):
            path = raw/f'process-{i}.csv'
            with path.open('w') as out:
                subprocess.run([exe,image,str(i),str(a.pairs),','.join(map(str,SIZES))],stdout=out,check=True)
            paths.append(path)
        check_rust()
        if sha(image)!=a.image_sha256 or sha(stage/'three-call.dylib')!=public_build['image_sha256']:
            raise ValueError('image changed during benchmarking')
        one = summarize(paths,a.pairs)
        three = import_three_call(a.three_call_receipt,reference,a.public_image,stage)
        report = dict(host=platform.platform(),fixed_schema_length=16,layout='Compact',alignment=8,
                      corpus_members=16,condition='Owning String and Makoto Text are prepared before timing. Rust calls '
                      'to_bytes_in::<String> and each timed implementation emits the entire frame into reused, equally sized output.',
                      comparison='CPU and elapsed values are paired within a route and process. The two routes were measured independently.',
                      adapter_image_sha256=sha(image),public_image_sha256=sha(a.public_image),benchmark_core=program,
                      compiler_sha256=sha(a.makotoc),public_build_sha256=sha(a.public_build),
                      public_signed_source=public_build['source_certificate'],rust_reference=reference,
                      reference_receipt_sha256=sha(a.reference),three_call_receipt_sha256=sha(a.three_call_receipt),
                      benchmark_sha256=sha(exe),sources={p.name:sha(p) for p in
                        [*sorted(stage.glob('*.py')),*sorted(stage.glob('*.rs')),stage/'clock.c',adapter/'bridge.c',adapter/'codec.c']},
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
    for name in ('norito','makotoc','public-image','public-core','public-build','reference','iroha','rlib','three-call-receipt','out'):
        parser.add_argument('--'+name,required=True,type=lambda x:Path(x).resolve())
    parser.add_argument('--image-sha256',required=True,help='pinned fixed-schema adapter image digest')
    parser.add_argument('--processes',type=int,default=5)
    parser.add_argument('--pairs',type=int,default=7)
    a=parser.parse_args()
    result=run(a)
    print(json.dumps({k:result[k]['clocks'] for k in ('one_call','three_call')},indent=2))
