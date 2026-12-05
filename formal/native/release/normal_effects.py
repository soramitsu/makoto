"""Check native normal-return values and memory effects against one linked Norito Core."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from core_verify import SELECTED
from coverage_audit import proof_inventory
from crc16 import run as check_crc16
from crc64_machine import check as check_crc64
from flow import PIN, words
from macho import Image, require
from norito import digest, sha, write_json
from release import containers, fields, fixtures, frames, literals, scalars, sha as sha_functions
from release.acyclic_progress import compile_module
from release.crc_span import check as crc_wrapper
from text_copy import run as check_copy
from text_object import run as check_text
from utf8 import run as check_utf8
from utf8_core import check as source_utf8

FAMILIES = ('core', 'encoder', 'crc64', 'crc16', 'text', 'sha', 'frames', 'literals', 'fields', 'containers', 'closed')


def check_scalar(imagefile, corefile, out, previous=None, log=None):
    cmd = [sys.executable, HERE.parent/'core_verify.py', '--object', imagefile,
           '--core', corefile, '--output', out]
    for name in sorted(SELECTED):
        cmd.extend(['--only', name])
    if previous:
        cmd.extend(['--replay', previous])
    subprocess.run(cmd, check=True, stdout=log, stderr=subprocess.STDOUT if log else None)
    result = json.loads((out/'core-results.json').read_bytes())
    require({r['name'] for r in result['entries']} == SELECTED, 'incomplete native scalar proof selection')
    return result


def check_text_entries(image, core, stage):
    source = stage / "utf8-source"
    source.mkdir(parents=True, exist_ok=True)
    source_utf8(core, source)
    entries = [
        {"name": name, "reachable_words": count,
         "domain": "valid span bounds" if name.endswith("::utf8_words") else "valid slice descriptors",
         "requires_entries": ["simdutf8::valid_utf8"] if name == "payload::valid_utf8" else []}
        for name, count in check_utf8(image, core, release=True).items()
    ]
    for full_source in (False, True):
        destination = stage / ("payload-copy" if full_source else "text-copy")
        destination.mkdir()
        entries.append(check_copy(image, core, destination, full_source=full_source))
    for name, count in check_text(image, core, stage / "text-object", release=True).items():
        entries.append({"name": name, "reachable_words": count,
                        "requires_entries": ["simdutf8::valid_utf8"] if name == "text::assign" else []})
    return entries


def count_rows(counts, dependencies=None):
    return [{"name": name, "reachable_words": count, "requires_entries": (dependencies or {}).get(name, [])}
            for name, count in counts.items()]


def generated_routines(image, core, crc, a2, literal_rows):
    formatter = next(row for row in literal_rows if row["name"] == "literal::format")
    require(formatter["cache_helper_total"], "incomplete literal cache contract")
    adapter = "_norito_generated_main"
    require(adapter in a2["entries"], "missing entry adapter proof")
    contracts = {
        crc["symbol"]: "CRC64 copy and polynomial recurrence",
        formatter["cache_helper"]["symbol"]: formatter["cache_helper"]["postcondition"],
        adapter: "Darwin library Unit entry adapter",
    }
    entries = {address for address, _ in image.core_entries(core).values()}
    routines = []
    for address in sorted(set(image.starts) - entries):
        symbol, code = image.function(address)
        require(symbol in contracts, "unproved generated routine " + symbol)
        routines.append({"symbol": symbol, "address": address, "bytes": len(code),
                         "machine_sha256": sha(code), "property": contracts[symbol]})
    require({row["symbol"] for row in routines} == contracts.keys(), "missing generated routine")
    return routines


def leaf_producers(image, core, stage, imagefile, corefile, definitions):
    return {
        'crc16': lambda: count_rows(
            {'literal::'+name: count for name,count in check_crc16(image, core, release=True).items()},
            {'literal::checksum':['literal::prefix_crc']}
        ),
        'text': lambda: check_text_entries(image, core, stage),
        'sha': lambda: sha_functions.run(image, core, stage),
        'frames': lambda: frames.run(image, core, stage/'frames', imagefile=imagefile,
                                     corefile=corefile, definitions=definitions),
        'literals': lambda: literals.run(image, core, stage/'literals'),
        'fields': lambda: fields.run(image, core, stage/'fields'),
    }


def dependent_groups(image, core, stage, groups, replay_domains=None):
    available = {row['name'] for rows in groups.values() for row in rows}
    groups['containers'] = containers.run(image, core, stage/'containers', available, replay_domains)
    available.update(row['name'] for row in groups['containers'])
    groups['closed'] = fixtures.run(image, core, stage/'closed', available)
    return groups


def adapter(image, stage):
    """Check the two-word Darwin C entry returns integer zero for all input registers."""
    pc, raw = image.symbol('_norito_generated_main')
    require(len(raw) == 8, 'unexpected generated Unit adapter size')
    machine = words(raw)
    code = ("import Lean\n"+(HERE/'progress.lean.inc').read_text()+
            "\nnamespace NativeUnitAdapter\nopen Norito.Release.Progress\n"+
            f"def raw : List Nat := {machine}\n"+
            "def run (code : List Nat) (regs : Regs) (sp : BitVec 64) (mem : Nat → UInt8) := do\n"
            "  let [.movz d v, .ret] ← decodeAll code | none\n"
            "  let after := write regs d v\n"
            "  return (after 30, after, sp, mem)\n"
            "theorem unitAdapter (regs : Regs) (sp : BitVec 64) (mem : Nat → UInt8) :\n"
            "    run raw regs sp mem = some (regs 30, write regs 0 0, sp, mem) := by rfl\n"
            "theorem changedResult (regs : Regs) (sp : BitVec 64) (mem : Nat → UInt8) :\n"+
            f"    run {[machine[0]^32,machine[1]]} regs sp mem = some (regs 30, write regs 0 1, sp, mem) := by rfl\n"+
            "end NativeUnitAdapter\nopen Lean in\nrun_cmd do\n"
            "  for nm in [``NativeUnitAdapter.unitAdapter,``NativeUnitAdapter.changedResult] do\n"
            "    for ax in ← collectAxioms nm do\n"
            "      unless #[`propext,`Quot.sound,`Classical.choice].contains ax do throwError \"unexpected axiom {ax}\"\n"
            "#print axioms NativeUnitAdapter.unitAdapter\n")
    stage.mkdir(parents=True,exist_ok=True)
    verified = compile_module(stage,'NativeUnitAdapter',code,[stage,PIN/'.lake/build/lib/lean'])
    return dict(symbol='_norito_generated_main',address=pc,machine_sha256=sha(raw),
                proof_sha256=verified,property='Darwin C entry returns integer zero without writing memory.')


def index(imagefile, corefile, stage, groups, *, compare=None):
    from release.verify import verification_sources
    image = Image(imagefile)
    source = corefile.read_bytes()
    core = json.loads(source)
    require(set(groups) == set(FAMILIES), 'incomplete native effect-family inventory')
    groups = {family: groups[family] for family in FAMILIES}
    evidence, callees = proof_inventory(image, core, groups)
    require(all(evidence.values()),'missing native return/effect evidence for '+
            ', '.join(name for name,rows in evidence.items() if not rows))
    require(all(set(deps) <= evidence.keys() for deps in callees.values()),'unproved native Core callee')
    generated = adapter(image, stage/'adapter')
    helper = json.loads((stage/'crc64/helper.json').read_bytes())
    require(helper['image_sha256'] == sha(image.data),'native CRC64 proof belongs to another image')
    generated_rows = generated_routines(image, core, helper, {'entries':[generated['symbol']]}, groups['literals'])
    require(any(row['machine_sha256'] == generated['machine_sha256'] and row['symbol'] == generated['symbol']
                for row in generated_rows), 'generated entry adapter differs')
    helper_names = {r['symbol'] for r in generated_rows}
    require(all(set(row.get('requires_helpers', [])) <= helper_names for rows in evidence.values() for row in rows),
            'an entry depends on an unchecked helper')
    write_json(stage/'entry-proofs.json',evidence)
    write_json(stage/'linked-callees.json',callees)
    rules = verification_sources()
    write_json(stage/'verification-sources.json',rules)
    report = dict(image_sha256=sha(image.data),core_sha256=sha(source),
                  core=digest('core',source.removesuffix(b'\n')),core_entries=len(evidence),
                  compiler_generated_routines=generated_rows,unit_adapter=generated,
                  proof_families={k:len(v) for k,v in groups.items()},
                  evidence_sha256=sha((stage/'entry-proofs.json').read_bytes()),
                  callees_sha256=sha((stage/'linked-callees.json').read_bytes()),
                  verification_sources_sha256=sha((stage/'verification-sources.json').read_bytes()),
                  scope='Native result and effect obligations on each entry’s stated ABI domain.',
                  whole_package_functional_refinement=False)
    if compare:
        previous = json.loads(compare.read_bytes())
        for key in ('image_sha256','core_sha256','evidence_sha256','callees_sha256','unit_adapter'):
            require(previous[key] == report[key], 'normal-return replay changed '+key)
    write_json(stage/'normal-effects.json',report)
    return report


def index_witnesses(archive, destination):
    """Index advisory LRAT witnesses by the exact DIMACS bytes emitted by Lean."""
    destination.mkdir(parents=True,exist_ok=True)
    for cnf in sorted(archive.rglob('problem.cnf')):
        proof = cnf.parent/'refutation.lrat'
        if not proof.is_file():
            continue
        with cnf.open('rb') as source:
            key = hashlib.file_digest(source, 'sha256').hexdigest()
        entry = destination/key
        if not entry.exists():
            entry.symlink_to(cnf.parent.resolve(),target_is_directory=True)


@contextmanager
def witnesses_from(archive):
    if not archive:
        yield
        return
    key = 'MAKOTO_CORE_WITNESS_INDEX'
    previous = os.environ.get(key)
    with tempfile.TemporaryDirectory(prefix='norito-effect-witnesses-') as tmp:
        index_witnesses(archive,Path(tmp))
        os.environ[key] = tmp
        try:
            yield
        finally:
            if previous is None:
                os.environ.pop(key, None)
            else:
                os.environ[key] = previous


def proof_directory(reportfile, report):
    archive = report.get('proof_directory', '.')
    require(archive == '.' or (Path(archive).name == archive and archive.startswith('proofs-')),
            'invalid normal effect archive name')
    return reportfile.resolve().parent/archive


def compare_replay(image, corefile, reportfile, groups):
    """Compare all regenerated native rows after the source-bound qualifier checked their proofs."""
    report = json.loads(reportfile.read_bytes())
    require(report['image_sha256'] == sha(image.data) and report['core_sha256'] == sha(corefile.read_bytes()),
            'normal effect receipt has different inputs')
    require(set(groups) - {'saniwa-a2'} == set(FAMILIES), 'incomplete regenerated normal effects')
    exact_groups = {family: groups[family] for family in FAMILIES}
    actual, loaded = proof_inventory(image, json.loads(corefile.read_bytes()), exact_groups)
    for name, key, checked in [('entry-proofs.json','evidence_sha256',actual),
                               ('linked-callees.json','callees_sha256',loaded)]:
        data = (proof_directory(reportfile,report)/name).read_bytes()
        require(sha(data) == report[key] and json.loads(data) == json.loads(json.dumps(checked)), 'native proof replay changed '+name)
    return sha(reportfile.read_bytes())


def run(imagefile, corefile, definitions, stage, previous=None):
    from release.verify import verification_sources
    imagefile,corefile,definitions,stage = (p.resolve() for p in (imagefile,corefile,definitions,stage))
    stage.mkdir(parents=True,exist_ok=True)
    rules = verification_sources()
    core = json.loads(corefile.read_bytes())
    image = Image(imagefile)
    source, linked = sha(corefile.read_bytes()), sha(image.data)
    replay = proof_directory(previous,json.loads(previous.read_bytes())) if previous else None
    producers = leaf_producers(image,core,stage,imagefile,corefile,definitions)
    producers.update(core=lambda:check_scalar(imagefile,corefile,stage/'core',replay/'core/core-results.json' if replay else None)['entries'],
                     encoder=lambda:scalars.check(imagefile,corefile,stage/'encoder',replay/'encoder/core-results.json' if replay else None)['entries'])
    def crc():
        out = stage/'crc64'
        h = check_crc64(imagefile,'_mk_crc64_xz_copy',True,out/'helper')
        write_json(out/'helper.json',h)
        return [crc_wrapper(image,core,h,out/'wrapper')]
    producers['crc64'] = crc
    for key in producers:
        (stage/key).mkdir(parents=True,exist_ok=True)
    def check(name):
        return name,producers[name]()
    with ThreadPoolExecutor(max_workers=3) as pool:
        groups = dict(pool.map(check, producers))
    dependent_groups(image,core,stage,groups,replay/'containers/reader-domains/domains.json' if replay else None)
    for key,rows in groups.items():
        write_json(stage/key/'entries.json',dict(checker=key,entries=rows,core_sha256=source,image_sha256=linked))
    require(sha(imagefile.read_bytes()) == linked and sha(corefile.read_bytes()) == source,'native inputs changed')
    require(rules == verification_sources(), 'proof rules changed during native effect verification')
    return index(imagefile,corefile,stage,groups,compare=previous)


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    for key in ('image','core','definitions','out'):
        cli.add_argument(key,type=Path)
    cli.add_argument('--witnesses',type=Path,help='reuse matching LRAT refutations from a previous proof tree')
    cli.add_argument('--replay',type=Path,help='recheck retained scalar/encoder and reader proofs and compare all entry rows')
    args = cli.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryDirectory(dir=out,prefix='.checking-') as tmp:
        stage = Path(tmp)/'proofs'
        archive = args.witnesses
        if not archive and args.replay:
            archive = proof_directory(args.replay,json.loads(args.replay.read_bytes()))
        with witnesses_from(archive):
            report = run(args.image,args.core,args.definitions,stage,args.replay)
        archive = Path(tempfile.mkdtemp(dir=out,prefix='proofs-'))
        stage.replace(archive)
        write_json(out/'normal-effects.json',dict(report,proof_directory=archive.name))
    print(f'Checked native return and effect obligations for {report["core_entries"]} Core entries.')
