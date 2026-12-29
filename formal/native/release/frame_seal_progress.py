"""Compose every native return path of the public frame reader and writers with its actual header, word and CRC callees."""

import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from utf8 import Routine
from core_binding import replay as replay_lrat, audit_module, encoded, run_checker, closed_observations, frame_packet
from macho import linkage, words
from macho import Image, require
from norito import sha, write_json
from release.acyclic_progress import compile_module, get_report, scan_claims
from core_binding import CRC_HELPER as HELPER, release_lean as lean


def public_domains(image, core, out, previous=None):
    """Check the public frame transfers and all six caller-domain proofs."""
    out = out.resolve()
    previous = previous.resolve() if previous else None
    imports, _ = linkage(image)
    public = {pc: core["fns"][i]["name"]["name"] for i,(pc,_) in image.core_entries(core).items()
              if core["fns"][i]["name"]["module"] == "frame"}
    data = dict(entries=sorted(public.items()), imports=sorted(imports.items()), wrapper=0, bodies=[])
    code = bytearray()
    inspection = "inspect_header"
    if "inspect_header_bounded" in public.values():
        inspection = "inspect_header_bounded"
        wrapper_pc, = (addr for addr, fn in public.items() if fn == "inspect_header")
        _, wrapper = image.function(wrapper_pc)
        data["wrapper"] = len(wrapper)
        code.extend(wrapper)
    statements, groups = [], []
    for name in ("write_header",inspection,"seal_frame","open_frame","write_frame"):
        packet = frame_packet(image, core, name, "handoff")
        body = packet["body"]
        symbol, raw = image.function(body["start"])
        require(public[body["start"]] == name and len(raw) == body["size"], "wrong public caller")
        if name == "write_header":
            mutations = packet["mutations"]
            groups.extend([(name, "plain"), (name, "padded")])
        else:
            groups.append((name, "calls"))
        code.extend(raw)
        data["bodies"].append(body)
        statements.extend(packet["claims"])
    pkg = HERE/"frame_paths"
    templates = [pkg/"Forwarded.lean.inc", HERE/"streaming_header.lean.inc",
                 pkg/"Calls.lean.inc", HERE.parent/"core_axioms.lean.inc"]
    forward,modules,rows,import_rows = json.loads(run_checker("release/frame_paths",["handoff"],
        [encoded(data), code, encoded(statements)], trailing=templates))
    require(bool(forward) == bool(data["wrapper"]), "missing default header proof")
    if forward:
        lean(out/"default-header", "Flow", (HERE.parent/"Flow.lean").read_text())
        lean(out/"default-header", "ForwardedHeader", forward)
    for (name,group),source in zip(groups,modules,strict=True):
        chunk = out/name/group
        if name == "write_frame":
            audit_module(chunk, "SliceDistance")
        if name == "open_frame":
            audit_module(chunk, "FramePadding")
        lean(chunk, "FrameCalls", source, sat=True, previous=previous/name/group if previous else None)
    for row in rows:
        if "frame_bytes" in row and "forwarded_registers" not in row:
            row["private_records"] = tuple(map(tuple,row["private_records"]))
    result = {"mutation_controls": mutations, "image_sha256": sha(image.data), "domain": "valid disjoint caller loans and private Darwin stack",
              "sites": rows, "memory_imports": import_rows}
    write_json(out/"domains.json",result)
    return result


def run(image, core, out, header, control, crc, *, name='seal_frame', replay=None):
    out, header, control, crc = (p.resolve() for p in (out,header,control,crc))
    out.mkdir(parents=True,exist_ok=True)
    require(name in ('seal_frame','write_frame'), 'unknown public writer')
    copy = name == 'write_frame'
    paths_module, module = ('WritePaths','WriteFrame') if copy else ('SealPaths','SealFrame')
    digest = sha(image.data)
    h = get_report(header,'header-progress.json',digest)
    c = get_report(crc,'progress.json',digest)
    data = frame_packet(image, core, name, "writer-progress")
    start = data["start"]
    _, raw = image.function(start)
    ids = {label: addr for addr, label in data["targets"]}
    require(h['entries']['frame::write_header']['pc'] == ids['write_header'] and c['address'] == ids['crc']
            and c['helper'] == '_mk_crc64_xz_copy', 'wrong seal-frame callee')
    require(sha((header/'HeaderProgress.lean').read_bytes()) == h['proof_sha256']
            and sha((crc/'Crc64Progress.lean').read_bytes()) == c['obligation_sha256'],
            'stale seal-frame callee proof')
    for label in ('Plain', 'Padded'):
        folder = header / label
        expected = h['guard_proofs'][label]
        require(set(expected) == {f'HeaderGuards{label}.lean', 'problem.cnf', 'refutation.lrat'}
                and all(sha((folder / name).read_bytes()) == value for name, value in expected.items()),
                'header guard source or LRAT evidence changed')
        replay_lrat(folder / 'problem.cnf', folder / 'refutation.lrat')
    deps = [out,header,header/'Plain',header/'Padded',control,crc]
    models = [HERE/'frame_paths'/(part+'.lean.inc') for part in ('Partition','NativeWriter','Done','ApplyHeader')]
    models.extend([HERE.parent/'core_axioms.lean.inc',HERE/'frame_seal_progress.lean.inc'])
    partition,source,records = json.loads(run_checker('release/frame_paths',['writers'],[encoded(data),raw],trailing=models))
    for record in records:
        record['guards'] = list(map(tuple,record['guards']))
        record['calls'] = list(map(tuple,record['calls']))
    loans = out/'arguments'
    if copy:
        audit_module(loans,'SliceDistance')
    lean(loans,paths_module,partition,sat=True,paths=deps,previous=replay.resolve() if replay else None)
    proof = compile_module(out,module,source,[*deps,loans])
    result = {'image_sha256':digest,'entry':'frame::'+name,'pc':start,'theorem':module+'.nativeReturns',
              'paths':records,'proof_sha256':proof,'partition_sha256':sha((loans/(paths_module+'.lean')).read_bytes()),
              'domain':'valid disjoint Darwin loans, legal Layout, private stack, returning libc and AArch64 PMULL'}
    write_json(out/('frame-write-progress.json' if copy else 'frame-seal-progress.json'),result)
    return result


def reader_loans(image, core):
    entry, = (i for i, fn in enumerate(core["fns"]) if fn["name"] == {"module":"frame", "name":"open_frame"})
    start, raw = image.core_entries(core)[entry]
    return start, raw, *frame_packet(image, core, "open_frame", "open-loans")


def open_frame(image, core, out, control, crc, replay=None):
    """Prove the frame reader returns through its header, padding scan and checksum call."""
    out, control, crc = (p.resolve() for p in (out,control,crc))
    out.mkdir(parents=True,exist_ok=True)
    digest = sha(image.data)
    ranks = get_report(control,'bounds.json',digest)['transitive']
    crc_result = get_report(crc,'progress.json',digest)
    require(sha((control/'Transitive.lean').read_bytes()) == ranks['source_sha256'] and
            sha((crc/'Crc64Progress.lean').read_bytes()) == crc_result['obligation_sha256'],'stale native reader callees')
    start, body, inspected, header, helper, hpc, cpc, theorem = reader_loans(image,core)
    require(helper == crc_result['address'] and crc_result['helper'] == '_mk_crc64_xz_copy','wrong reader CRC target')
    cap = ranks['entry_bounds']['frame::'+inspected]
    args, program, head, calls, nonzero = scan_claims(
        image,start,body,theorem,mode='frame',header=header,helper=helper,header_site=hpc,helper_site=cpc,bound=cap)
    loans = out/'arguments'
    lean(loans,'OpenReaderLoans',args,sat=True,previous=replay.resolve() if replay else None)
    proof = compile_module(out,'OpenFrame',program,[out,loans,control,crc])
    result = dict(image_sha256=digest,entry='frame::open_frame',pc=start,proof_sha256=proof,words=len(body)//4,
                  padding=dict(head=head,all_zero=head+16,nonzero=nonzero,bound='4 * padding length'),
                  calls=dict(calls),callee_header_bound=cap,
                  arguments={n:sha((loans/n).read_bytes()) for n in ('OpenReaderLoans.lean','problem.cnf','refutation.lrat')},
                  domain='typed nonwrapping input and schema, private stack, disjoint result, terminating Darwin ABI helpers')
    write_json(out/'frame-open-progress.json',result)
    return result


def fixture_domains(imagefile, corefile, out, previous=None):
    im = Image(imagefile)
    core = json.loads(corefile.read_bytes())
    out = out.resolve()
    entries = im.core_entries(core)
    by_addr = {a:f["name"]["module"]+"::"+f["name"]["name"] for i,f in enumerate(core["fns"])
               if i in entries for a,_ in [entries[i]]}
    traces = closed_observations(im, core)
    fixtures,code = [],bytearray()
    for fid,(start,body) in entries.items():
        fn = core["fns"][fid]
        if fn["name"]["module"] != "frame" or not fn["test"]:
            continue
        require(fn["ret"]=="Unit" and not any(fn[k] for k in ("params","requires","effects")),
                "closed Unit fixture required")
        name = "_mk_fn" + str(fid)
        require(im.symbol(name) == (start,body), "fixture entry changed")
        trace = traces[fid]
        require(trace["start"] == start, "different closed frame entry")
        fixtures.append(dict(fid=fid, start=start, size=len(body), unit=trace["unit"],
                             observed=trace["observed"], seen=trace["seen"]))
        code.extend(body)
    data = dict(entries=sorted(by_addr.items()), fixtures=fixtures)
    templates = [HERE/"frame_paths/Loans.lean.inc", HERE/"frame_paths/Slot.lean.inc"]
    source,results = json.loads(run_checker("release/frame_paths",["domains"],[encoded(data),code],trailing=templates))
    lean(out,"ClosedFrameLoans",source)
    report=dict(image_sha256=sha(im.data),core_sha256=sha(corefile.read_bytes()),sites=results,
                assumptions=["valid private Darwin stack; incoming SP is aligned",
                             "stable process canary", "certified frame and CRC64 callees"])
    if previous is not None:
        require(json.loads(previous.read_bytes()) == report, "fixture call-site replay mismatch")
    write_json(out/"fixture-domains.json",report)
    return report


def fixtures(image, core, out, writer, header, control, crc):
    out,writer,header,control,crc=(p.resolve() for p in (out,writer,header,control,crc))
    out.mkdir(parents=True,exist_ok=True)
    digest=sha(image.data)
    receipt=get_report(writer,'frame-write-progress.json',digest)
    require(sha((writer/'WriteFrame.lean').read_bytes())==receipt['proof_sha256'] and
            sha((writer/'arguments/WritePaths.lean').read_bytes())==receipt['partition_sha256'],'stale frame writer proof')
    ranks=get_report(control,'bounds.json',digest)['transitive']['entry_bounds']
    entries=image.core_entries(core)
    names={base:core['fns'][i]['name']['name'] for i,(base,_) in entries.items() if core['fns'][i]['name']['module']=='frame'}
    names[image.address('_mk_crc64_xz_copy')]='crc'
    imports,_=linkage(image)
    stops=sorted(addr for addr,name in imports.items() if name in ('___stack_chk_fail','_exit'))
    paths = [out,writer,writer/'arguments',header,header/'Plain',header/'Padded',control,crc]
    templates = [HERE/'frame_paths'/(part+'.lean.inc') for part in ('Fixture','Helper','Scalar','Header','Writer')]
    rows={}
    traces = closed_observations(image, core)
    for fid,(start,body) in entries.items():
        fn=core['fns'][fid]
        if not fn['test'] or start not in names:
            continue
        require(fn['ret']=='Unit' and not any(fn[k] for k in ('params','requires','effects')),'non-closed frame test')
        trace = traces[fid]
        require(trace["start"] == start, "different frame fixture entry")
        data = {key: trace[key] for key in ("fid", "start", "binders", "args", "unit", "lines", "guards", "visits", "calls")}
        data.update(names=sorted(names), imports=sorted(imports), stops=stops, limits=ranks)
        source,row = json.loads(run_checker('release/frame_paths',['fixture'],[encoded(data),body],trailing=templates))
        require(row['module']=='FrameFixture'+str(fid), 'different frame fixture module')
        row['proof_sha256'] = compile_module(out,row['module'],source,paths)
        row['reached_transfers'] = [tuple(site) for site in row['reached_transfers']]
        rows['frame::'+names[start]] = row
    expected=7 if 'inspect_header_bounded' in names.values() else 5
    require(len(rows)==expected,'missing or unexpected frame fixture')
    result={'entries':rows,'image_sha256':digest,'domain':'closed Unit fixtures, aligned private Darwin stack, stable process guard and proved callee ABI'}
    write_json(out/'frame-fixture-progress.json',result)
    return result


def encoder_seal(image, core, out, seal, header, control, crc):
    out, seal, header, control, crc = (p.resolve() for p in (out,seal,header,control,crc))
    out.mkdir(parents=True, exist_ok=True)
    from native_suite import bind_buffers, caller_cases
    bind_buffers("fields", core)
    entries = {'::'.join(core['fns'][i]['name'][key] for key in ('module','name')): Routine(*row)
               for i,row in image.core_entries(core).items()}
    encoder, child = entries['encoder::seal'], entries['frame::seal_frame']
    digest = sha(image.data)
    proof = get_report(seal,'frame-seal-progress.json',digest)
    require(proof['pc'] == child.base and proof['proof_sha256'] == sha((seal/'SealFrame.lean').read_bytes())
            and proof['partition_sha256'] == sha((seal/'arguments/SealPaths.lean').read_bytes()),
            'seal wrapper callee proof changed')
    caller_cases(encoder, "encoder", "seal", child.base)
    templates = [HERE/'frame_paths/Encoder.lean.inc', HERE/'encoder_seal_machine.lean.inc',
                 HERE/'encoder_seal_progress.lean.inc']
    data = dict(start=encoder.base, target=child.base, seen=sorted(encoder.seen))
    code = b''.join(w.to_bytes(4,'little') for w in encoder.words)
    source,row = json.loads(run_checker('release/frame_paths',['encoder'],[encoded(data),code],trailing=templates))
    proof_hash = compile_module(out,'EncoderSeal',source,
                                [out,seal,seal/'arguments',header,header/'Plain',header/'Padded',control,crc])
    result = {'image_sha256':digest, 'entry':'encoder::seal', **row, 'proof_sha256':proof_hash,
              'domain':proof['domain'], 'theorem':'EncoderSeal.nativeReturns'}
    write_json(out/'encoder-seal-progress.json',result)
    return result


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    for k in ('image','core','out'):
        cli.add_argument(k,type=Path)
    cli.add_argument('archives',nargs='*',type=Path,help='[HEADER] CONTROL CRC except for domains and public')
    cli.add_argument('--entry',choices=('seal_frame','write_frame','open_frame','fixtures','encoder','domains','public'),
                     default='seal_frame')
    cli.add_argument('--frame-proof',type=Path,help='write_frame archive for fixtures or seal_frame archive for encoder')
    cli.add_argument('--replay-arguments',type=Path)
    cli.add_argument('--replay',type=Path,help='previous fixture-domains.json for domains, or previous proof directory for public')
    a = cli.parse_args()
    if a.entry not in ('public','domains') and a.replay:
        cli.error('--replay applies to domains and public')
    if a.entry == 'public':
        if a.archives or a.frame_proof or a.replay_arguments:
            cli.error('public expects IMAGE CORE OUT and optionally --replay DIR')
        report = public_domains(Image(a.image),json.loads(a.core.read_bytes()),a.out,a.replay)
        print('Verified public frame call domains:',len(report['sites']))
    elif a.entry == 'domains':
        if a.archives or a.frame_proof or a.replay_arguments:
            cli.error('domains expects IMAGE CORE OUT and optionally --replay REPORT')
        report = fixture_domains(a.image,a.core,a.out,a.replay)
        print('Verified private frame call domains:',len(report['sites']))
    elif a.entry in ('fixtures','encoder'):
        if len(a.archives) != 3 or a.frame_proof is None or a.replay_arguments:
            cli.error('fixtures and encoder expect --frame-proof DIR IMAGE CORE OUT HEADER CONTROL CRC')
        check = fixtures if a.entry == 'fixtures' else encoder_seal
        result = check(Image(a.image),json.loads(a.core.read_bytes()),a.out,a.frame_proof,*a.archives)
        print(list(result['entries']) if a.entry == 'fixtures' else result['entry'])
    elif a.frame_proof is not None:
        cli.error('--frame-proof applies to fixtures and encoder')
    elif a.entry == 'open_frame':
        if len(a.archives) != 2:
            cli.error('open_frame expects IMAGE CORE OUT CONTROL CRC')
        result = open_frame(Image(a.image),json.loads(a.core.read_bytes()),a.out,*a.archives,replay=a.replay_arguments)
        print(result['entry'])
    else:
        if len(a.archives) != 3:
            cli.error('frame writers expect IMAGE CORE OUT HEADER CONTROL CRC')
        result = run(Image(a.image),json.loads(a.core.read_bytes()),a.out,*a.archives,name=a.entry,replay=a.replay_arguments)
        print(result['entry'])
